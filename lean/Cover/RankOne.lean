/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.Coupon
public import Cover.Simplex
import Mathlib.Tactic
/-! # Exact solution of the cover-time Bellman equations on weighted complete graphs -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Expected cost for any nonempty set of coupons still missing. The input
b is the toll per iid proposal. At x the actual mean jump-chain toll is
b(x)/(1-a(x)). -/
def rankWait (a b : V → ℝ) (S : Finset V) (x : V) : ℝ :=
  (if S.Nonempty then b x else 0)+∑ i,a i*b i*coupon a (S.erase i)

theorem coupon_first_step (a : V → ℝ) (ha : ∀ i, 0<a i) (total : ∑ i,a i=1) (S : Finset V) :
    coupon a S = (if S.Nonempty then 1 else 0) + ∑ j,a j*coupon a (S.erase j) := by
  rcases S.eq_empty_or_nonempty with rfl|non
  · simp [coupon,waitAux]
  have hm := sum_pos (fun i _ => ha i) non
  have e := (eq_div_iff hm.ne').mp (coupon_rec a S)
  have split := sum_add_sum_compl S (fun j => a j*coupon a (S.erase j))
  have comp : ∑ j∈Sᶜ,a j*coupon a (S.erase j) = (∑ j∈Sᶜ,a j)*coupon a S := by
    rw [sum_mul]; apply sum_congr rfl; intro j hj; rw [erase_eq_of_notMem (mem_compl.mp hj)]
  have t := sum_add_sum_compl S a; rw [total] at t
  rw [if_pos non,←split,comp]
  nlinarith only [e,congrArg (fun z : ℝ => z*coupon a S) t]

theorem rank_wait_equations (a b : V → ℝ) (ha : ∀ i, 0<a i) (total : ∑ i,a i=1) :
    (∀ x,rankWait a b ∅ x=0) ∧ ∀ S : Finset V, S.Nonempty → ∀ x,
    rankWait a b S x=b x+∑ j,a j*rankWait a b (S.erase j) j := by
  refine ⟨fun x => by simp [rankWait,coupon,waitAux],?_⟩
  intro S hn x
  simp only [rankWait,if_pos hn,mul_add,sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [sum_comm (f := fun j i => a j*(a i*b i*coupon a ((S.erase j).erase i))),←sum_add_distrib]
  apply sum_congr rfl; intro i _
  conv_lhs => rw [coupon_first_step a ha total (S.erase i),mul_add,mul_sum]
  simp only [mul_ite,mul_one,mul_zero,ite_mul]
  congr 1
  apply sum_congr rfl; intro j _
  have commute : (S.erase i).erase j = (S.erase j).erase i := by
    ext k; simp only [mem_erase]; tauto
  rw [commute]; ring

/-- Uniqueness on admissible states, by induction on the missing set.
This lets the closed formula be used with any implementation of the
first-step recursion. -/
theorem rank_wait_unique (a b : V → ℝ) (ha : ∀ i, 0<a i) (total : ∑ i,a i=1)
    (F : Finset V → V → ℝ) (empty : ∀ x,F ∅ x=0)
    (bell : ∀ S : Finset V, S.Nonempty → ∀ x ∉ S, F S x=b x+∑ j,a j*F (S.erase j) j) :
    ∀ S : Finset V, ∀ x ∉ S, F S x=rankWait a b S x := by
  classical
  intro S
  refine Finset.strongInductionOn S ?_
  intro S ih
  intro x hx
  obtain ⟨z,recEq⟩ := rank_wait_equations a b ha total
  rcases S.eq_empty_or_nonempty with rfl|hn
  · rw [empty,z]
  let Δ (i : V) := F S i-rankWait a b S i
  let c := ∑ j,a j*(F (S.erase j) j-rankWait a b (S.erase j) j)
  have fixed (i : V) (hi : i∉S) : Δ i=c := by
    dsimp [Δ,c]; rw [bell S hn i hi,recEq S hn i,add_sub_add_left_eq_sub,←sum_sub_distrib]
    apply sum_congr rfl; intro j _; ring
  have val : c=(∑ j∈Sᶜ,a j)*c := by
    dsimp only [c] at ⊢
    conv_lhs => rw [←sum_add_sum_compl S]
    have vanish : (∑ j∈S,a j*(F (S.erase j) j-rankWait a b (S.erase j) j))=0 := by
      apply sum_eq_zero; intro j hj; rw [ih (S.erase j) (erase_ssubset hj) j (notMem_erase j S),sub_self,mul_zero]
    rw [vanish,zero_add,sum_mul]; apply sum_congr rfl; intro j hj
    rw [erase_eq_of_notMem (mem_compl.mp hj)]
    exact congrArg (a j*·) (fixed j (mem_compl.mp hj))
  have m := sum_pos (fun j _ => ha j) hn
  have t := sum_add_sum_compl S a; rw [total] at t
  have small : (∑ j∈Sᶜ,a j)≠1 := by linarith
  have cz : c=0 := by by_contra hc; exact small (by apply mul_right_cancel₀ hc; simpa using val.symm)
  exact sub_eq_zero.mp ((fixed x hx).trans cz)

end Cover
