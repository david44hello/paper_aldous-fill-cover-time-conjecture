/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
/-! # Finite coupon waiting-time equations -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [DecidableEq V]

def waitAux (a : V → ℝ) : ℕ → Finset V → ℝ
  | 0, _ => 0
  | n+1, S => (1+∑ i∈S,a i*waitAux a n (S.erase i))/(∑ i∈S,a i)

def coupon (a : V → ℝ) (S : Finset V) : ℝ := waitAux a S.card S

private theorem aux_eq (a : V → ℝ) (n : ℕ) (S : Finset V) (h : S.card≤n) :
    waitAux a n S=coupon a S := by
  induction n generalizing S with
  | zero =>
    have : S=∅ := card_eq_zero.mp (by omega)
    simp [this,coupon,waitAux]
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with rfl|hn
    · simp [coupon,waitAux]
    · obtain ⟨m,hm⟩ : ∃ m, S.card=m+1 := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hn).ne'
      unfold coupon; rw [hm,waitAux,waitAux]
      congr 2
      apply sum_congr rfl; intro i hi
      rw [ih _ (by rw [card_erase_of_mem hi]; omega)]
      exact congrArg (a i * ·) (by dsimp [coupon]; rw [card_erase_of_mem hi,hm]; rfl)

theorem coupon_rec (a : V → ℝ) (S : Finset V) :
    coupon a S = (1+∑ i∈S,a i*coupon a (S.erase i))/(∑ i∈S,a i) := by
  rw [←aux_eq a (S.card+1) S (by omega),waitAux]
  congr 2
  apply sum_congr rfl; intro i hi
  rw [aux_eq _ _ _ (card_erase_le ..)]

theorem coupon_harmonic (a : V → ℝ) (pos : ∀ i, 0<a i) (S : Finset V) :
    (S.card:ℝ)*(harmonic S.card:ℝ) ≤ (∑ i∈S,a i)*coupon a S := by
  classical
  refine Finset.strongInductionOn S ?_
  intro S ih
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp
  have mass := sum_pos (fun i _ => pos i) hn
  rw [coupon_rec,mul_div_cancel₀ _ mass.ne']
  obtain ⟨m,hm⟩ : ∃ m, S.card=m+1 := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hn).ne'
  by_cases m0 : m=0
  · subst m
    obtain ⟨i,rfl⟩ := card_eq_one.mp hm
    norm_num [coupon,waitAux,harmonic_succ,harmonic_zero]
  let s := ∑ i∈S,a i
  have sm (i) (hi : i∈S) : 0<s-a i := by
    have e := sum_erase_add S a hi
    have p := sum_pos (fun j _ => pos j) (s := S.erase i) (card_pos.mp (by rw [card_erase_of_mem hi,hm]; omega))
    dsimp [s]; linarith
  have lowerErase (i) (hi : i∈S) : (m:ℝ)*(harmonic m:ℝ)/(s-a i) ≤ coupon a (S.erase i) := by
    have p := ih (S.erase i) (erase_ssubset hi)
    rw [card_erase_of_mem hi,hm,Nat.add_sub_cancel] at p
    have e := sum_erase_add S a hi
    rw [div_le_iff₀ (sm i hi)]
    change _ + _ = s at e
    rw [show s-a i=∑ j∈S.erase i,a j by linarith,mul_comm (coupon ..)]; exact p
  have cs := sq_sum_div_le_sum_sq_div S (fun _ => (1:ℝ)) (g := fun i => s-a i) sm
  have sd : (∑ i∈S,(s-a i))=m*s := by rw [sum_sub_distrib,sum_const,hm,nsmul_eq_mul]; change _-s=_; push_cast; ring
  simp only [sum_const,nsmul_eq_mul,mul_one,one_pow,sd,hm,Nat.cast_succ] at cs
  have mp : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero m0
  have spos : 0<s := mass
  have hcs := (div_le_iff₀ (mul_pos mp spos)).mp cs
  have es : ∑ i∈S,a i/(s-a i)=s*(∑ i∈S,1/(s-a i))-(m+1) := by
    rw [mul_sum,←show (∑ _i∈S,(1:ℝ))=(m:ℝ)+1 by simp [hm],←sum_sub_distrib]
    apply sum_congr rfl; intro i hi; field_simp [(sm i hi).ne']; ring
  have mult : (m:ℝ)+1 ≤ m*(∑ i∈S,a i/(s-a i)) := by rw [es]; nlinarith only [hcs]
  have ge := sum_le_sum (s := S) (fun i hi => mul_le_mul_of_nonneg_left (lowerErase i hi) (pos i).le)
  have rewriteSum : ∑ i∈S,a i*(m*(harmonic m:ℝ)/(s-a i)) = (harmonic m:ℝ)*(m*(∑ i∈S,a i/(s-a i))) := by
    simp only [mul_sum]; apply sum_congr rfl; intro i _; ring
  rw [rewriteSum] at ge
  rw [hm,harmonic_succ]; push_cast
  have hh : (0:ℝ)≤harmonic m := by exact_mod_cast (show 0≤harmonic m by unfold harmonic; positivity)
  have nz : (m:ℝ)+1≠0 := by positivity
  have eq : ((m:ℝ)+1)*((harmonic m:ℝ)+( (m:ℝ)+1)⁻¹)=((m:ℝ)+1)*harmonic m+1 := by field_simp
  rw [eq]; nlinarith only [mul_le_mul_of_nonneg_left mult hh,ge]

end Cover
