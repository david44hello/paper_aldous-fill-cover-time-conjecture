/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
/-! # Sharp cubic moment estimates on the finite probability simplex -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset Real
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def cliqueGap (a : V → ℝ) : ℝ :=
  let n := (Fintype.card V : ℝ)
  let q := ∑ i, a i^2
  (n-1)*(q-∑ i,a i^3)+(1-q)^2/(n-1)-(1-q)

/-- The sharp third-moment extremizer has one large coordinate and all
remaining coordinates equal. The quadratic majorant below works even on
a proper face of the simplex. -/
theorem cubic_envelope (a : V → ℝ) (total : ∑ i,a i=1) (size : 2≤Fintype.card V) :
    let n := (Fintype.card V:ℝ)
    let t := √((n*(∑ i,a i^2)-1)/(n-1))
    let l := (1-t)/n
    let h := (1+(n-1)*t)/n
    (∀ i, a i≤h) ∧ (∑ i,a i^3) ≤ h^3+(n-1)*l^3 ∧
      (∑ i,a i^2)=h^2+(n-1)*l^2 := by
  classical
  let n := (Fintype.card V:ℝ)
  let q := ∑ i,a i^2
  let t := √((n*q-1)/(n-1))
  let l := (1-t)/n
  let h := (1+(n-1)*t)/n
  change (∀ i,a i≤h) ∧ _ ≤ h^3+(n-1)*l^3 ∧ q=_
  have nn : 2≤n := by dsimp [n]; exact_mod_cast size
  have np : 0<n := by linarith
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1:ℝ)) a
  simp only [one_mul,one_pow,total,sum_const,card_univ,nsmul_eq_mul,mul_one,one_pow] at cs
  have t0 : 0≤t := sqrt_nonneg _
  have t2 : t^2*(n-1)=n*q-1 := (eq_div_iff (by linarith : n-1≠0)).mp
    (sq_sqrt (div_nonneg (by dsimp [q,n]; linarith) (by linarith)))
  have vals (i) : a i ≤ h := by
    have m := sum_mul_sq_le_sq_mul_sq (univ.erase i) (fun _ : V => (1:ℝ)) a
    have a1 := sum_erase_add univ a (mem_univ i)
    have a2 := sum_erase_add univ (fun j => a j^2) (mem_univ i)
    rw [total] at a1
    change _ + _ = q at a2
    simp only [one_mul,one_pow,sum_const,card_erase_of_mem (mem_univ i),card_univ,nsmul_eq_mul,mul_one] at m
    rw [Nat.cast_sub (by omega : 1≤Fintype.card V),Nat.cast_one] at m
    have var : (n*a i-1)^2 ≤ ((n-1)*t)^2 := by
      rw [mul_pow]
      have small : n*(a i)^2-2*a i+1 ≤ (n-1)*q := by
        rw [show ∑ j∈univ.erase i,a j=1-a i by linarith,
          show ∑ j∈univ.erase i,a j^2=q-a i^2 by linarith] at m
        dsimp [n] at *; nlinarith only [m]
      nlinarith only [mul_le_mul_of_nonneg_left small np.le, congrArg (fun x : ℝ => (n-1)*x) t2]
    apply (le_div_iff₀ np).mpr
    have e := (sq_le_sq.mp var)
    rw [abs_of_nonneg (mul_nonneg (by linarith : 0≤n-1) t0)] at e
    linarith only [(le_abs_self _).trans e]
  have mu : h+(n-1)*l=1 := by dsimp [h,l]; field_simp; ring
  have second : q=h^2+(n-1)*l^2 := by
    dsimp [h,l]; field_simp
    nlinarith only [congrArg (fun x : ℝ => n*x) t2]
  have maj (i) : a i^3 ≤ (h+2*l)*a i^2-(2*h*l+l^2)*a i+h*l^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr (vals i)) (sq_nonneg (a i-l))]
  have m := sum_le_sum (s := univ) fun i _ => maj i
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,total,mul_one,sum_const,nsmul_eq_mul,card_univ] at m
  change ∑ i,a i^3 ≤ (h+2*l)*q-(2*h*l+l^2)+h*(n*l^2) at m
  refine ⟨vals,m.trans_eq ?_,second⟩
  rw [second]; linear_combination (2*h*l+l^2)*mu

/-- The paper's B_CS is nonnegative; in the open simplex it vanishes
precisely at uniform mass. -/
theorem clique_gap_nonneg (a : V → ℝ) (pos : ∀ i, 0<a i) (total : ∑ i,a i=1)
    (size : 3≤Fintype.card V) :
    0≤cliqueGap a ∧ (cliqueGap a=0 ↔ ∀ i,a i=1/(Fintype.card V:ℝ)) := by
  let n := (Fintype.card V:ℝ)
  let q := ∑ i,a i^2
  let t := √((n*q-1)/(n-1))
  let l := (1-t)/n
  let h := (1+(n-1)*t)/n
  have nn : 3≤n := by dsimp [n]; exact_mod_cast size
  have np : 0<n := by linarith
  have d : 0<n-1 := by linarith
  obtain ⟨vals,third,second⟩ := cubic_envelope a total (by omega)
  change (∀ i,a i≤h) at vals
  change (∑ i,a i^3)≤h^3+(n-1)*l^3 at third
  change q=h^2+(n-1)*l^2 at second
  have lt (i) : a i<1 := by
    rw [←total,←univ.add_sum_erase a (mem_univ i)]
    have non : (univ.erase i).Nonempty := card_pos.mp (by simp [card_erase_of_mem]; omega)
    linarith [sum_pos (fun j _ => pos j) non]
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have q1 : q<1 := by rw [←total]; exact sum_lt_sum_of_nonempty univ_nonempty fun i _ => by nlinarith [mul_pos (pos i) (sub_pos.mpr (lt i))]
  have t0 : 0≤t := sqrt_nonneg _
  have t1 : t<1 := (Real.sqrt_lt' zero_lt_one).mpr (by rw [div_lt_iff₀ d]; nlinarith [mul_lt_mul_of_pos_left q1 np])
  let L := (n-1)/n^2*(1-t)*t^2*(n^2-3*n+1-t)
  have bound : L ≤ cliqueGap a := by
    change L ≤ (n-1)*(q-_)+(1-q)^2/(n-1)-(1-q)
    calc
      _ = (n-1)*(q-(h^3+(n-1)*l^3))+(1-q)^2/(n-1)-(1-q) := by
        rw [second]; unfold L h l; field_simp; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_left third q) d.le]
  have last : 0<n^2-3*n+1-t := by nlinarith [mul_nonneg np.le (sub_nonneg.mpr nn)]
  have good : 0≤L := by unfold L; positivity [sub_pos.mpr t1]
  refine ⟨good.trans bound,⟨fun eq => ?_,fun unif => ?_⟩⟩
  · have zero : t=0 := by
      by_contra ne; have : 0<L := by unfold L; positivity [sub_pos.mpr t1,sq_pos_of_ne_zero ne]
      linarith
    intro i
    have le (j) : a j ≤ 1/n := by simpa [h,zero] using vals j
    by_contra hne
    have strict : (∑ j,a j)<∑ _j : V, 1/n :=
      sum_lt_sum (fun j _ => le j) ⟨i,mem_univ _,lt_of_le_of_ne (le i) hne⟩
    simp [total,n,np.ne'] at strict
  · unfold cliqueGap; simp_rw [unif]; simp [nsmul_eq_mul]; field_simp; ring

end Cover
