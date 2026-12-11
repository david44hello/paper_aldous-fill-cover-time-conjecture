/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic
/-! # Positive definiteness of the cover Green matrix from the Dynkin factorization -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

open Matrix
open scoped MatrixOrder

theorem laplacian_regularization (L : Matrix V V ℝ) (hL : L.PosSemidef)
    (ker : ∀ x : V → ℝ,L *ᵥ x=0 → ∃ c : ℝ, x=fun _ => c)
    (μ : V → ℝ) (mass : ∑ i,μ i=1) : (L+vecMulVec μ μ).PosDef := by
  have sym : (vecMulVec μ μ).IsHermitian := by
    ext i j; simp [conjTranspose_apply,vecMulVec,mul_comm]
  apply PosDef.of_dotProduct_mulVec_pos (hL.isHermitian.add sym)
  intro x hx
  have sq : x ⬝ᵥ (vecMulVec μ μ *ᵥ x) = (μ ⬝ᵥ x)^2 := by
    rw [vecMulVec_mulVec]; change (∑ i,x i*(μ i*(μ ⬝ᵥ x)))=_
    simp only [←mul_assoc,←sum_mul]; change (x ⬝ᵥ μ)*_=_; rw [dotProduct_comm x μ,sq]
  rw [star_trivial,add_mulVec,dotProduct_add,sq]
  have non := hL.dotProduct_mulVec_nonneg x; rw [star_trivial] at non
  by_contra! neg
  have zero : L *ᵥ x=0 := hL.dotProduct_mulVec_zero_iff.mp (by rw [star_trivial]; nlinarith only [neg,non,sq_nonneg (μ ⬝ᵥ x)])
  obtain ⟨c,rfl⟩ := ker x zero
  have mx : μ ⬝ᵥ (fun _ => c)=c := by simp [dotProduct,←sum_mul,mass]
  rw [mx] at neg
  have : c=0 := by nlinarith only [non,neg,sq_nonneg c]
  exact hx (by ext; simp [this])

private theorem markov_eigen_pos (P : Matrix V V ℝ) (nn : ∀ i j,0≤P i j)
    (rows : ∀ i,∑ j,P i j=1) (unique : ∀ y : V → ℝ,(∑ i,y i)=0 → Pᵀ *ᵥ y=y → y=0)
    (μ : V → ℝ) (mass : ∑ i,μ i=1) (g : ℝ) (gp : 0<g)
    (y : V → ℝ) (yn : y≠0) (l : ℝ)
    (ev : ∀ i,y i-(Pᵀ *ᵥ y) i+μ i*(g*∑ j,y j)=l*y i) : 0<l := by
  by_contra! neg
  have ma : ∑ i,(Pᵀ *ᵥ y) i=∑ i,y i := by
    simp only [mulVec,dotProduct,transpose_apply]; rw [sum_comm]; simp only [←sum_mul,rows,one_mul]
  have s := sum_congr (s₁ := univ) rfl (fun i _ => ev i)
  simp only [sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,ma,sub_self,zero_add,mass,one_mul] at s
  have z : (∑ i,y i)=0 := by
    by_contra h; have := mul_right_cancel₀ h s; linarith
  have p : ∀ i,(Pᵀ *ᵥ y) i=(1-l)*y i := by
    intro i; have e := ev i; rw [z,mul_zero,mul_zero] at e; linarith
  by_cases lz : l=0
  · exact yn (unique y z (funext (fun i => by simpa [lz] using p i)))
  have normBound : ∑ i,|(Pᵀ *ᵥ y) i| ≤ ∑ i,|y i| := by
    calc
      _ ≤ ∑ i,∑ j,|P j i*y j| := sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
      _ = _ := by simp only [abs_mul,abs_of_nonneg (nn _ _)]; rw [sum_comm]; simp only [←sum_mul,rows,one_mul]
  simp only [p,abs_mul,abs_of_nonneg (by linarith : 0≤1-l),←mul_sum] at normBound
  have nz : ∃ i,y i≠0 := by simpa [funext_iff] using yn
  obtain ⟨i,hi⟩ := nz
  have yp : 0<∑ j,|y j| := lt_of_lt_of_le (abs_pos.mpr hi) (single_le_sum (fun j _ => abs_nonneg (y j)) (mem_univ i))
  nlinarith only [normBound,mul_pos (lt_of_le_of_ne neg lz |> neg_pos.mpr) yp]

/-- Finite matrix form of Lemma 2.1(3). A last-discovery matrix may
have transient states. Uniqueness is imposed only on signed stationary
vectors of mass zero. -/
theorem cover_green_posdef (G L P : Matrix V V ℝ) (sym : G.IsHermitian)
    (hL : L.PosSemidef) (ker : ∀ x : V → ℝ,L *ᵥ x=0 → ∃ c : ℝ,x=fun _ => c)
    (dynkin : L*G=1-Pᵀ) (nn : ∀ i j,0≤P i j) (rows : ∀ i,∑ j,P i j=1)
    (unique : ∀ y : V → ℝ,(∑ i,y i)=0 → Pᵀ *ᵥ y=y → y=0)
    (μ : V → ℝ) (mass : ∑ i,μ i=1) (g : ℝ) (gp : 0<g)
    (equil : G *ᵥ μ=fun _ => g) : G.PosDef := by
  let K := L+vecMulVec μ μ
  have kp : K.PosDef := laplacian_regularization L hL ker μ mass
  let B := CFC.sqrt K
  have bs : B.IsHermitian := (CFC.sqrt_nonneg K).posSemidef.isHermitian
  have bb : B*B=K := by simpa [B,←sq] using CFC.sq_sqrt K kp.posSemidef.nonneg
  have bu : IsUnit B := (isUnit_pow_iff (by decide : 2≠0)).mp (by rw [sq,bb]; exact kp.isUnit)
  let A := Bᴴ*G*B
  have herm : A.IsHermitian := isHermitian_conjTranspose_mul_mul B sym
  apply (Matrix.IsUnit.posDef_star_left_conjugate_iff bu).mp
  apply herm.posDef_iff_eigenvalues_pos.mpr
  intro j
  let x : V → ℝ := ⇑(herm.eigenvectorBasis j)
  have xn : x≠0 := (WithLp.ofLp_eq_zero 2).ne.2 (herm.eigenvectorBasis.orthonormal.ne_zero j)
  let y := B *ᵥ x
  have yn : y≠0 := fun e => xn (mulVec_injective_of_isUnit bu (e.trans (mulVec_zero B).symm))
  have symμ : μ ᵥ* G=fun _ => g := by
    rw [←mulVec_transpose,←conjTranspose_eq_transpose_of_trivial G,sym.eq,equil]
  have kg : K*G=1-Pᵀ+vecMulVec μ (fun _ => g) := by
    unfold K; rw [add_mul,dynkin,vecMulVec_mul,symμ]
  have ev := herm.mulVec_eigenvectorBasis j
  change A *ᵥ x=herm.eigenvalues j • x at ev
  have lift : (K*G) *ᵥ y=herm.eigenvalues j • y := by
    calc
      _ = B *ᵥ (A *ᵥ x) := by
        dsimp only [A,y]; rw [bs.eq,←bb]; simp only [mulVec_mulVec,Matrix.mul_assoc]
      _ = _ := by rw [ev,mulVec_smul]
  apply markov_eigen_pos P nn rows unique μ mass g gp y yn (herm.eigenvalues j)
  intro i; rw [kg,add_mulVec,sub_mulVec,one_mulVec,vecMulVec_mulVec] at lift
  simpa [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,dotProduct,←mul_sum,mul_comm] using congrFun lift i

/-- The constant equilibrium potential and its sign follow from the
stationarity equation, connectivity and positive diagonal occupation. -/
theorem green_equilibrium (G L P : Matrix V V ℝ)
    (ker : ∀ x : V → ℝ,L *ᵥ x=0 → ∃ c : ℝ,x=fun _ => c)
    (dynkin : L*G=1-Pᵀ) (entries : ∀ i j,0≤G i j) (diag : ∀ i,0<G i i)
    (μ : V → ℝ) (non : ∀ i,0≤μ i) (mass : ∑ i,μ i=1) (stat : Pᵀ *ᵥ μ=μ) :
    ∃ g : ℝ,0<g ∧ G *ᵥ μ=fun _ => g := by
  obtain ⟨g,eq⟩ := ker (G *ᵥ μ) (by rw [mulVec_mulVec,dynkin,sub_mulVec,one_mulVec,stat,sub_self])
  have positive : ∃ i,0<μ i := by
    by_contra! h; have e : ∀ i,μ i=0 := fun i => le_antisymm (h i) (non i)
    simp [e] at mass
  obtain ⟨i,hi⟩ := positive
  refine ⟨g,?_,eq⟩
  have e := congrFun eq i
  change ∑ j,G i j*μ j=g at e
  rw [←e]; exact lt_of_lt_of_le (mul_pos (diag i) hi) (single_le_sum (fun j _ => mul_nonneg (entries i j) (non j)) (mem_univ i))

theorem green_variational (G : Matrix V V ℝ) (pd : G.PosDef) (μ ν : V → ℝ)
    (mass : ∑ i,μ i=1) (mass' : ∑ i,ν i=1) (g : ℝ) (equil : G *ᵥ μ=fun _ => g) :
    ν ⬝ᵥ (G *ᵥ ν) = g+(ν-μ) ⬝ᵥ (G *ᵥ (ν-μ)) ∧
      g≤ν ⬝ᵥ (G *ᵥ ν) ∧ (ν ⬝ᵥ (G *ᵥ ν)=g ↔ ν=μ) := by
  have col (x : V → ℝ) : x ⬝ᵥ (G *ᵥ μ)=(∑ i,x i)*g := by rw [equil]; simp [dotProduct,←sum_mul]
  have row : μ ⬝ᵥ (G *ᵥ ν)=ν ⬝ᵥ (G *ᵥ μ) := by
    rw [dotProduct_mulVec,←mulVec_transpose,←conjTranspose_eq_transpose_of_trivial G,pd.isHermitian.eq,dotProduct_comm]
  have e : ν ⬝ᵥ (G *ᵥ ν) = g+(ν-μ) ⬝ᵥ (G *ᵥ (ν-μ)) := by
    rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,row,col,col,mass,mass']; ring
  have nn := pd.posSemidef.dotProduct_mulVec_nonneg (ν-μ); rw [star_trivial] at nn
  refine ⟨e,by linarith,⟨?_,?_⟩⟩
  · intro eq; by_contra ne; have gt := pd.dotProduct_mulVec_pos (sub_ne_zero.mpr ne)
    rw [star_trivial] at gt; linarith
  · rintro rfl; simp [col,mass]

end Cover
