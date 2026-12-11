/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
/-! # Resistance simplex minimum for arbitrary weighted cycles -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Conditional Cauchy on the complement of each coordinate gives the
sharp cycle inequality without enumerating triples. -/
theorem resistance_simplex (p : V → ℝ) (hp : ∀ i,0<p i) (total : ∑ i,p i=1)
    (size : 2≤Fintype.card V) :
    (Fintype.card V : ℝ)*(Fintype.card V-1) ≤ (∑ i,1/p i)*(1-∑ i,p i^2) := by
  let n : ℝ := Fintype.card V
  have key (j : V) : (1-p j)+(n-1)^2*p j ≤ (∑ i,1/p i)*(p j*(1-p j)) := by
    let S := univ.erase j
    have hm : ∑ i∈S,p i=1-p j := by have e := sum_erase_add univ p (mem_univ j); rw [total] at e; dsimp [S]; linarith
    have hpos : 0<1-p j := by rw [←hm]; apply sum_pos (fun i _ => hp i); apply card_pos.mp; simp [S,card_erase_of_mem]; omega
    have cs := sq_sum_div_le_sum_sq_div S (fun _ => (1:ℝ)) (g := p) (fun i _ => hp i)
    simp only [sum_const,one_pow,nsmul_eq_mul,mul_one,hm] at cs
    have card : (S.card:ℝ)=n-1 := by simp [S,n,card_erase_of_mem,Nat.cast_sub (by omega : 1≤Fintype.card V)]
    rw [card] at cs
    have q := (div_le_iff₀ hpos).mp cs
    rw [←univ.add_sum_erase (fun i => 1/p i) (mem_univ j)]
    have cancel : (1/p j)*(p j*(1-p j))=1-p j := by field_simp [(hp j).ne']
    rw [add_mul,cancel]
    change _ ≤ _ + (∑ i∈S,1/p i)*_
    nlinarith only [mul_le_mul_of_nonneg_left q (hp j).le]
  have e := sum_le_sum (s := univ) fun j _ => key j
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,total,mul_one] at e
  have split : ∑ j,p j*(1-p j)=1-∑ j,p j^2 := by
    simp_rw [mul_sub,mul_one,←sq,sum_sub_distrib,total]
  rw [split] at e
  change n*(n-1)≤_
  dsimp [n] at *; linarith only [e]

/-- Lemma 6.1's sharp resistance bound directly in the original edge
weights, including the loop multiplier. The harmonic hitting probabilities
may take any real values in this inequality. -/
theorem cycle_resistance_bound (r θ : V → ℝ) (hr : ∀ i,0<r i) (size : 3≤Fintype.card V)
    (T : ℝ) (pos : 0<T) :
    let R := ∑ i,r i
    let T₀ := 2*∑ i,1/r i
    T/T₀*((Fintype.card V:ℝ)*(Fintype.card V-1)/2) ≤
      T/2*∑ i,(r i*(R-r i)/R)*(θ i^2+(1-θ i)^2) := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let R := ∑ i,r i
  let a (i) := r i/R
  let U := ∑ i,1/r i
  have Rp : 0<R := sum_pos (fun i _ => hr i) univ_nonempty
  have Up : 0<U := sum_pos (fun i _ => by positivity [hr i]) univ_nonempty
  have h := resistance_simplex a (fun i => div_pos (hr _) Rp) (by dsimp [a]; rw [←sum_div]; exact div_self Rp.ne') (by omega)
  have inv : ∑ i,1/a i=R*U := by unfold U; rw [mul_sum]; apply sum_congr rfl; intro i _; dsimp [a]; field_simp
  have rs : ∑ i,r i*(R-r i)/R=R*(1-∑ i,a i^2) := by
    calc
      _ = ∑ i,(r i-R*a i^2) := by
        apply sum_congr rfl; intro i _; dsimp [a]; field_simp [Rp.ne']
      _ = _ := by rw [sum_sub_distrib,←mul_sum]; change R-R*_=_; ring
  have scale (i) : 0≤r i*(R-r i)/R :=
    div_nonneg (mul_nonneg (hr _).le (sub_nonneg.mpr (single_le_sum (fun j _ => (hr j).le) (mem_univ i)))) Rp.le
  have b := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (show 1/2 ≤ θ i^2+(1-θ i)^2 by nlinarith [sq_nonneg (θ i-1/2)]) (scale i)
  rw [←sum_mul,rs] at b
  rw [inv] at h
  change T/(2*U)*_ ≤ T/2*_
  have lo : (Fintype.card V:ℝ)*(Fintype.card V-1)/(2*U) ≤ _ := (div_le_iff₀ (by positivity : 0<2*U)).mpr
    (show _ ≤ (∑ i,(r i*(R-r i)/R)*(θ i^2+(1-θ i)^2))*(2*U) by nlinarith only [h,mul_le_mul_of_nonneg_left b Up.le])
  convert mul_le_mul_of_nonneg_left lo (show 0≤T/2 by positivity) using 1 <;> ring

end Cover
