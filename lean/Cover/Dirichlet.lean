/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.Electrical
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
/-! # Finite cover-time and hitting-time systems on a connected network -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def connectedWeights (w : V → V → ℝ) : Prop :=
  ∀ S : Finset V,S.Nonempty → S≠univ → ∃ i∈S,∃ j∉S,0<w i j

theorem maximum_principle (w : V → V → ℝ) (nn : ∀ i j,0≤w i j) (conn : connectedWeights w)
    (S : Finset V) (hn : S.Nonempty) (f : V → ℝ) (bd : ∀ i∈S,f i≤0)
    (sub : ∀ i∉S,laplace w f i≤0) : ∀ i,f i≤0 := by
  intro a; by_contra! ha
  obtain ⟨v,_,maximal⟩ := (univ : Finset V).exists_max_image f ⟨a,mem_univ _⟩
  let M := univ.filter (fun j => f j=f v)
  have vp : 0<f v := ha.trans_le (maximal _ (mem_univ _))
  have nz : M≠univ := by
    obtain ⟨b,hb⟩ := hn; intro e; have h : b∈M := e ▸ mem_univ _
    have eq := (mem_filter.mp h).2; linarith [bd b hb]
  obtain ⟨i,hi,j,hj,edge⟩ := conn M ⟨v,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ nz
  have top := (mem_filter.mp hi).2
  have lt : f j<f i := lt_of_le_of_ne (top ▸ maximal _ (mem_univ _))
    (fun eq => hj (mem_filter.mpr ⟨mem_univ _,eq.trans top⟩))
  have pos := mul_pos edge (sub_pos.mpr lt)
  have p := single_le_sum (s := univ) (f := fun k => w i k*(f i-f k))
    (fun k _ => mul_nonneg (nn i k) (sub_nonneg.mpr (top ▸ maximal _ (mem_univ _)))) (mem_univ j)
  have ih : i∉S := fun h => by linarith [bd i h]
  exact (not_lt_of_ge (sub i ih)) (pos.trans_le p)

theorem laplace_linear (w : V → V → ℝ) (f g : V → ℝ) (a b c : ℝ) (x : V) :
    laplace w (fun i => a*f i+b*g i+c) x=a*laplace w f x+b*laplace w g x := by
  unfold laplace; rw [mul_sum,mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro j _; ring

theorem dirichlet_solve (w : V → V → ℝ) (nn : ∀ i j,0≤w i j) (conn : connectedWeights w)
    (S : Finset V) (hn : S.Nonempty) (d b : V → ℝ) :
    ∃ f : V → ℝ,(∀ i∈S,f i=b i) ∧ ∀ i∉S,laplace w f i=d i := by
  let A : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f i => if i∈S then f i else laplace w f i
      map_add' := by
        intro f g; ext i; by_cases hi : i∈S <;> simp [hi,laplace,←sum_add_distrib]; apply sum_congr rfl; intro j _; ring
      map_smul' := by
        intro a f; ext i; by_cases hi : i∈S <;> simp [hi,laplace,mul_sum]; apply sum_congr rfl; intro j _; ring }
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr; intro f eq
    have h (i) := congrFun eq i
    have bd (i) (hi : i∈S) : f i=0 := by simpa [A,hi] using h i
    have int (i) (hi : i∉S) : laplace w f i=0 := by simpa [A,hi] using h i
    have upper := maximum_principle w nn conn S hn f (fun i hi => (bd i hi).le) (fun i hi => (int i hi).le)
    have lower := maximum_principle w nn conn S hn (fun i => -f i) (fun i hi => by simp [bd i hi])
      (fun i hi => by have z := laplace_linear w f f (-1) 0 0 i; simpa [int i hi] using z.le)
    ext i; change f i=0; exact le_antisymm (upper i) (by have := lower i; linarith)
  obtain ⟨f,hf⟩ := (LinearMap.injective_iff_surjective.mp inj) (fun i => if i∈S then b i else d i)
  exact ⟨f,fun i hi => by simpa [A,hi] using congrFun hf i,fun i hi => by simpa [A,hi] using congrFun hf i⟩

def coverSystem (w : V → V → ℝ) (d : V → ℝ) (F : Finset V → V → ℝ) : Prop :=
  (∀ i,F ∅ i=0) ∧ ∀ S : Finset V,S.Nonempty →
    (∀ i∈S,F S i=F (S.erase i) i) ∧ ∀ i∉S,laplace w (F S) i=d i

/-- Existence for the full finite cover-time equations. At a target the
current vertex is removed immediately. At every other vertex the
equation uses the physical degree including the self-loop. -/
theorem cover_system_exists (w : V → V → ℝ) (nn : ∀ i j,0≤w i j) (conn : connectedWeights w)
    (d : V → ℝ) : ∃ F,coverSystem w d F := by
  classical
  let solve (S : Finset V) (b : V → ℝ) : V → ℝ :=
    if non : S.Nonempty then (dirichlet_solve w nn conn S non d b).choose else fun _ => 0
  let F (S : Finset V) : V → ℝ := S.strongInductionOn
    (fun A ih => solve A (fun i => if hi : i∈A then ih (A.erase i) (erase_ssubset hi) i else 0))
  have unfoldF (S : Finset V) : F S=solve S (fun i => if i∈S then F (S.erase i) i else 0) := by
    unfold F; rw [strongInductionOn_eq]
  refine ⟨F,fun i => by rw [unfoldF]; simp [solve],?_⟩
  intro S hn
  have e := (dirichlet_solve w nn conn S hn d (fun i => if i∈S then F (S.erase i) i else 0)).choose_spec
  have eq : F S=(dirichlet_solve w nn conn S hn d (fun i => if i∈S then F (S.erase i) i else 0)).choose := by
    conv_lhs => rw [unfoldF]; simp [solve,hn]
  rw [eq]; exact ⟨fun i hi => by simpa [hi] using e.1 i hi,e.2⟩

theorem cover_comparison (w : V → V → ℝ) (nn : ∀ i j,0≤w i j) (conn : connectedWeights w)
    (d : V → ℝ) (F U : Finset V → V → ℝ) (sol : coverSystem w d F)
    (init : ∀ i,U ∅ i≤0) (bd : ∀ S : Finset V,∀ i∈S,U S i≤U (S.erase i) i)
    (sub : ∀ S : Finset V,S.Nonempty → ∀ i∉S,laplace w (U S) i≤d i) :
    ∀ S : Finset V,∀ i,U S i≤F S i := by
  intro S; refine strongInductionOn S ?_; intro S ih
  rcases S.eq_empty_or_nonempty with rfl|hn
  · intro i; rw [sol.1]; exact init i
  have z := maximum_principle w nn conn S hn (fun i => U S i-F S i)
    (fun i hi => sub_nonpos.mpr (by rw [(sol.2 S hn).1 i hi]; exact (bd S i hi).trans (ih _ (erase_ssubset hi) i)))
    (fun i hi => by have eq := laplace_linear w (U S) (F S) 1 (-1) 0 i
                    simp only [one_mul,neg_one_mul,←sub_eq_add_neg,add_zero] at eq
                    rw [eq,(sol.2 S hn).2 i hi]; exact sub_nonpos.mpr (sub S hn i hi))
  exact fun i => sub_nonpos.mp (z i)

theorem cover_system_unique (w : V → V → ℝ) (nn : ∀ i j,0≤w i j) (conn : connectedWeights w)
    (d : V → ℝ) (F G : Finset V → V → ℝ) (hF : coverSystem w d F) (hG : coverSystem w d G) :
    F=G := by
  have comp (U W : Finset V → V → ℝ) (u : coverSystem w d U) (v : coverSystem w d W) :=
    cover_comparison w nn conn d W U v (fun i => (u.1 i).le)
      (fun S i hi => ((u.2 S ⟨i,hi⟩).1 i hi).le) (fun S hn i hi => ((u.2 S hn).2 i hi).le)
  ext S i; exact le_antisymm (comp F G hF hG S i) (comp G F hG hF S i)

theorem cover_first_step (w : V → V → ℝ) (s : V → ℝ) (F : Finset V → V → ℝ)
    (sol : coverSystem w (fun i => edgeDegree w i+s i) F) (S : Finset V) (hn : S.Nonempty)
    (x : V) (hx : x∉S) :
    (edgeDegree w x+s x)*F S x =
      (edgeDegree w x+s x)+s x*F S x+∑ j,w x j*F (S.erase j) j := by
  have val (j : V) : F (S.erase j) j=F S j := by
    by_cases h : j∈S
    · exact ((sol.2 S hn).1 j h).symm
    · rw [erase_eq_of_notMem h]
  have e := (sol.2 S hn).2 x hx
  simp only [laplace,mul_sub,sum_sub_distrib,←sum_mul] at e
  simp only [val,edgeDegree]
  dsimp [edgeDegree] at e; linarith

end Cover
