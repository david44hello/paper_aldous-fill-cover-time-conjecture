/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.RankOne
import Mathlib.Tactic
/-! # Rank-one conductances, cover equations and stationary costs -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def degree (a s : V → ℝ) (i : V) : ℝ := a i*(1-a i)+s i

def cliqueCost (a s : V → ℝ) : ℝ :=
  (∑ x, degree a s x * rankWait a (fun i => degree a s i/a i) (univ.erase x) x) /
    ∑ x, degree a s x

/-- The physical first-step system with a self-loop at x and conductance
a(x)a(j) to every other j has exactly one solution on admissible states. -/
theorem conductance_bellman (a s : V → ℝ) (ha : ∀ i,0<a i) (total : ∑ i,a i=1)
    (F : Finset V → V → ℝ) (empty : ∀ x,F ∅ x=0)
    (step : ∀ S : Finset V, S.Nonempty → ∀ x ∉ S,
      degree a s x*F S x = degree a s x + s x*F S x +
        ∑ j∈univ.erase x, a x*a j*F (S.erase j) j) :
    ∀ S : Finset V, ∀ x ∉ S, F S x = rankWait a (fun i => degree a s i/a i) S x := by
  apply rank_wait_unique a _ ha total F empty
  intro S hn x hx
  have h := step S hn x hx
  rw [←univ.add_sum_erase (fun j => a j*F (S.erase j) j) (mem_univ x),erase_eq_of_notMem hx]
  have sub : ∑ j∈univ.erase x,a x*a j*F (S.erase j) j =
      a x*∑ j∈univ.erase x,a j*F (S.erase j) j := by simp_rw [mul_assoc,mul_sum]
  rw [sub] at h
  field_simp [(ha x).ne']; unfold degree at *; nlinarith only [h]

theorem stationary_cost_identity (a s : V → ℝ) (ha : ∀ i,0<a i) (size : 2≤Fintype.card V)
    (ht : (∑ i,degree a s i)≠0) :
    (∑ i,degree a s i)*cliqueCost a s =
      ∑ x,(degree a s x*(degree a s x/a x) + ∑ i,degree a s x*degree a s i*
        coupon a ((univ.erase x).erase i)) := by
  unfold cliqueCost; rw [mul_div_cancel₀ _ ht]
  apply sum_congr rfl; intro x _
  have hn : (univ.erase x).Nonempty := card_pos.mp (by simp [card_erase_of_mem]; omega)
  simp only [rankWait,if_pos hn,mul_add,mul_sum,mul_div_cancel₀ _ (ha _).ne']
  congr 1; apply sum_congr rfl; intro i _; field_simp [(ha i).ne']

theorem uniform_rank_cost (m : ℕ) (c : ℝ) (hc : 0<c) (S : Finset V) (hs : S.card=m) :
    coupon (fun _ : V => c) S = (harmonic m:ℝ)/c := by
  subst m
  refine Finset.strongInductionOn S ?_
  intro S ih
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp [coupon,waitAux,harmonic_zero]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hn).ne'
  rw [coupon_rec]
  have e : ∀ i∈S, c*coupon (fun _ : V => c) (S.erase i) = (harmonic m:ℝ) := by
    intro i hi; rw [ih _ (erase_ssubset hi),card_erase_of_mem hi,hm,Nat.succ_sub_one,mul_div_cancel₀ _ hc.ne']
  rw [sum_congr rfl e,sum_const,sum_const,hm,harmonic_succ]; push_cast
  simp only [nsmul_eq_mul]; push_cast
  field_simp; ring

end Cover

