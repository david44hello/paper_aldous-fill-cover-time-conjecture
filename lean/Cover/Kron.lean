/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.Green
import Mathlib.Tactic
/-! # Cover-occupation block decomposition and leaf deletion -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

open Matrix

/-- Adding a vertex with exit distribution p in the Kron formula.
The correction Q is the product of the last-discovery kernel and the
grounded Green matrix. The scalar r is the reciprocal loopless degree. -/
def coverBlock (G Q : Matrix V V ℝ) (p : V → ℝ) (r : ℝ) :
    Matrix (Option V) (Option V) ℝ
  | some i,some j => G i j + Q i j
  | some i,none => (G *ᵥ p) i
  | none,some j => (p ᵥ* G) j
  | none,none => r+p ⬝ᵥ (G *ᵥ p)

/-- The additional vertex transfers its mass to p. The rest of the
energy is exactly the grounded correction and the diagonal holding term. -/
theorem cover_schur_energy (G Q : Matrix V V ℝ) (p : V → ℝ) (r : ℝ) (ν : Option V → ℝ) :
    let v := fun i => ν (some i)
    let m := ν none
    let lift := v + m • p
    ν ⬝ᵥ (coverBlock G Q p r *ᵥ ν) =
      lift ⬝ᵥ (G *ᵥ lift) + v ⬝ᵥ (Q *ᵥ v) + m^2*r := by
  let v := fun i => ν (some i)
  let m := ν none
  change _ = (v+m • p) ⬝ᵥ _ + _ + _
  have someRow (i : V) : (coverBlock G Q p r *ᵥ ν) (some i) =
      (G *ᵥ p) i*m+(G *ᵥ v) i+(Q *ᵥ v) i := by
    simp only [mulVec,dotProduct,Fintype.sum_option,coverBlock,add_mul,sum_add_distrib,v,m]; ring
  have top : (coverBlock G Q p r *ᵥ ν) none =
      (r+p ⬝ᵥ (G *ᵥ p))*m + p ⬝ᵥ (G *ᵥ v) := by
    change (∑ j,coverBlock G Q p r none j*ν j)=_
    rw [Fintype.sum_option,dotProduct_mulVec p G v]; rfl
  have outer : ν ⬝ᵥ (coverBlock G Q p r *ᵥ ν) =
      m*((r+p ⬝ᵥ (G *ᵥ p))*m + p ⬝ᵥ (G *ᵥ v))+
        m*(v ⬝ᵥ (G *ᵥ p))+v ⬝ᵥ (G *ᵥ v)+v ⬝ᵥ (Q *ᵥ v) := by
    change (∑ j,ν j*(coverBlock G Q p r *ᵥ ν) j)=_
    rw [Fintype.sum_option,top]
    simp only [someRow,mul_add,←mul_assoc,sum_add_distrib,←sum_mul]
    dsimp only [m,v,dotProduct]; ring
  rw [outer,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_smul,smul_dotProduct,
      smul_dotProduct,dotProduct_smul]; simp only [smul_eq_mul]; ring

theorem cover_kron_monotone (G Q : Matrix V V ℝ) (p : V → ℝ) (r g : ℝ)
    (pp : ∀ i,0≤p i) (mass : ∑ i,p i=1) (nn : ∀ i j,0≤Q i j)
    (minimum : ∀ z : V → ℝ,(∀ i,0≤z i) → (∑ i,z i)=1 → g≤z ⬝ᵥ (G *ᵥ z))
    (ν : Option V → ℝ) (non : ∀ i,0≤ν i) (prob : ∑ i,ν i=1) :
    g+(ν none)^2*r ≤ ν ⬝ᵥ (coverBlock G Q p r *ᵥ ν) := by
  rw [cover_schur_energy]
  have h := minimum ((fun i => ν (some i))+ν none • p)
    (fun i => add_nonneg (non _) (mul_nonneg (non _) (pp i))) (by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,mass,mul_one]
      rwa [Fintype.sum_option,add_comm] at prob)
  have e : 0≤(fun i => ν (some i)) ⬝ᵥ (Q *ᵥ (fun i => ν (some i))) :=
    sum_nonneg fun i _ => mul_nonneg (non _) (sum_nonneg fun j _ => mul_nonneg (nn _ _) (non _))
  linarith

theorem cover_leaf_gain (G Q : Matrix V V ℝ) (p q : V → ℝ) (r g : ℝ)
    (pp : ∀ i,0≤p i) (mass : ∑ i,p i=1)
    (dom : ∀ i j,q i*r≤Q i j)
    (minimum : ∀ z : V → ℝ,(∀ i,0≤z i) → (∑ i,z i)=1 → g≤z ⬝ᵥ (G *ᵥ z))
    (ν : Option V → ℝ) (non : ∀ i,0≤ν i) (prob : ∑ i,ν i=1)
    (stationary : ∑ i,ν (some i)*q i=ν none) :
    g+ν none*r ≤ ν ⬝ᵥ (coverBlock G Q p r *ᵥ ν) := by
  rw [cover_schur_energy]
  rw [Fintype.sum_option] at prob
  let v := fun i => ν (some i)
  let m := ν none
  have h := minimum (v+m • p) (fun i => add_nonneg (non _) (mul_nonneg (non _) (pp i))) (by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,mass,mul_one,v,m]; linarith)
  have lower := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_right (dom i j) (non (some j))) (non (some i))
  have e : (∑ i,v i*∑ j,q i*r*v j) = m*r*(∑ j,v j) := by
    simp only [←mul_sum,←mul_assoc,←sum_mul,v,m,stationary]
  change (∑ i,v i*∑ j,q i*r*v j) ≤ v ⬝ᵥ (Q *ᵥ v) at lower
  rw [e] at lower; change m+∑ j,v j=1 at prob
  change g+m*r≤(v+m • p) ⬝ᵥ _+v ⬝ᵥ _+m^2*r
  nlinarith only [lower,h,congrArg (fun z : ℝ => (m*r)*z) prob]

end Cover

