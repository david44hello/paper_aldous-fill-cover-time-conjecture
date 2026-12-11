/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.Electrical
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Tactic
/-! # Leaf peeling and the conditional Kron harmonic induction -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def leafCoeff (m : ℕ) : ℝ := ((harmonic m:ℝ)-1/2)/m

private theorem harmonic_mono (j k : ℕ) (h : j≤k) : (harmonic j:ℝ)≤harmonic k := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [harmonic_succ]; push_cast; linarith only [ih, inv_nonneg.mpr (by positivity : (0:ℝ)≤k+1)]

private theorem leaf_difference (k : ℕ) (hk : 2≤k) :
    0<leafCoeff k-leafCoeff (k+1) ∧ ((k:ℝ)+1)^2*(leafCoeff k-leafCoeff (k+1))=
      ((k:ℝ)+1)*leafCoeff k-1 := by
  have second : (harmonic 2:ℝ)=3/2 := by norm_num [harmonic_succ,harmonic_zero]
  have H := harmonic_mono 2 k hk
  rw [second] at H
  have kp : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have e : ((k:ℝ)+1)^2*(leafCoeff k-leafCoeff (k+1))=((k:ℝ)+1)*leafCoeff k-1 := by
    unfold leafCoeff; rw [harmonic_succ]; push_cast; field_simp; ring
  refine ⟨?_,e⟩
  have gt : 0<((k:ℝ)+1)*leafCoeff k-1 := by
    unfold leafCoeff; rw [←mul_div_assoc,sub_pos,lt_div_iff₀ kp]
    nlinarith only [mul_le_mul_of_nonneg_left H kp.le,H]
  exact pos_of_mul_pos_right (e.trans_gt gt) (sq_nonneg _)

theorem leaf_peeling (ρ μ : V → ℝ) (k : ℕ) (hk : 2≤k) (card : Fintype.card V=k+1)
    (rpos : ∀ i,0<ρ i) (mass : ∑ i,μ i=1) (R g : ℝ) (paths : ∑ i,ρ i≤R)
    (peel : ∀ i,leafCoeff k*(R-ρ i)+μ i*ρ i ≤ g) :
    leafCoeff (k+1)*R ≤ g := by
  let m := (k:ℝ)+1
  have mp : 0<m := by dsimp [m]; positivity
  have cn : (Fintype.card V:ℝ)=m := by dsimp [m]; exact_mod_cast card
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have rp := sum_pos (fun i _ => rpos i) univ_nonempty
  have ip := sum_pos (fun i _ => one_div_pos.mpr (rpos i)) univ_nonempty
  have cs := sq_sum_div_le_sum_sq_div univ (fun _ : V => (1:ℝ)) (g := ρ) (fun i _ => rpos i)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_pow,cn] at cs
  have bound : m^2 ≤ R*∑ i,1/ρ i := by
    nlinarith only [(div_le_iff₀ rp).mp cs,mul_le_mul_of_nonneg_right paths ip.le]
  obtain ⟨diff,eq⟩ := leaf_difference k hk
  change m^2*_ = m*_-1 at eq
  have sum := sum_le_sum (s := univ) fun i _ =>
    (show (leafCoeff k*R-g)*(1/ρ i) ≤ leafCoeff k-μ i by
      rw [mul_one_div,div_le_iff₀ (rpos i)]; linarith only [peel i])
  rw [←mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,cn,mass] at sum
  by_contra! lt
  nlinarith only [mul_lt_mul_of_pos_right lt ip,mul_le_mul_of_nonneg_left bound diff.le,sum,eq]

theorem tree_resistance_scale (r : V → ℝ) (hr : ∀ i,0<r i) :
    2*(Fintype.card V:ℝ)^2 ≤ (2*∑ i,1/r i)*(∑ i,r i) := by
  rcases isEmpty_or_nonempty V with h|h
  · simp
  have rp := sum_pos (fun i _ => hr i) univ_nonempty
  have cs := sq_sum_div_le_sum_sq_div univ (fun _ : V => (1:ℝ)) (g := r) (fun i _ => hr i)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,one_pow] at cs
  nlinarith only [(div_le_iff₀ rp).mp cs]

/-- The degree-weighted gap is precisely the extra premise in
Conjecture 9.1. The trace estimate is obtained from the conductances. -/
theorem kron_harmonic_step (w : V → V → ℝ) (diag : ∀ i,w i i=0)
    (pos : ∀ i,0<edgeDegree w i) (k : ℕ) (kp : 0<k) (size : Fintype.card V=k+2)
    (g : ℝ) (child : V → ℝ) (tracePos : ∀ v,0<kronTrace w v)
    (inductionBound : ∀ v,(k:ℝ)*(harmonic k:ℝ)≤kronTrace w v*child v)
    (gap : 1≤∑ v,edgeDegree w v*(g-child v)) :
    ((k:ℝ)+1)*(harmonic (k+1):ℝ) ≤ (∑ v,edgeDegree w v)*g := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let d := edgeDegree w
  let t := kronTrace w
  let T := ∑ i,d i
  have tp : 0<T := sum_pos (fun i _ => pos i) univ_nonempty
  have den : 0<∑ i,d i*t i := sum_pos (fun i _ => mul_pos (pos i) (tracePos i)) univ_nonempty
  have cs := sq_sum_div_le_sum_sq_div univ d (g := fun i => d i*t i) (fun i _ => mul_pos (pos i) (tracePos i))
  have simpFrac (i : V) : d i^2/(d i*t i)=d i/t i := by field_simp [(pos i).ne',(tracePos i).ne']
  simp_rw [simpFrac] at cs
  have trace := weighted_kron_trace w diag pos k size
  change _ ≤ (k:ℝ)/(k+1)*T^2 at trace
  have kk : (0:ℝ)<k := by exact_mod_cast kp
  have nn : 0<(∑ i,d i/t i) := sum_pos (fun i _ => div_pos (pos i) (tracePos i)) univ_nonempty
  have hs : ((k:ℝ)+1) ≤ k*∑ i,d i/t i := by
    have h := ((div_le_iff₀ den).mp cs).trans (mul_le_mul_of_nonneg_left trace nn.le)
    change T^2 ≤ _ at h
    field_simp at h
    nlinarith only [h, sq_pos_of_pos tp, mul_pos_iff_of_pos_right (sq_pos_of_pos tp) (a := (k:ℝ)+1-k*∑ i,d i/t i)]
  have H : (0:ℝ)≤harmonic k := by exact_mod_cast (show 0≤harmonic k by unfold harmonic; positivity)
  have bound := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (tracePos i)).mpr (by simpa [mul_comm] using inductionBound i)) (pos i).le
  have split (i : V) : d i*((k:ℝ)*(harmonic k:ℝ)/t i)=((harmonic k:ℝ)*k)*(d i/t i) := by ring
  change (∑ i,d i*((k:ℝ)*(harmonic k:ℝ)/t i))≤_ at bound
  simp_rw [split,←mul_sum] at bound
  simp only [mul_sub,sum_sub_distrib,←sum_mul] at gap
  rw [harmonic_succ]; push_cast
  have one : ((k:ℝ)+1)*((k:ℝ)+1)⁻¹=1 := mul_inv_cancel₀ (by positivity)
  dsimp only [d,t] at *
  nlinarith only [bound,gap,mul_le_mul_of_nonneg_left hs H,one]

end Cover

