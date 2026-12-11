/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.Clique
import Mathlib.Tactic
/-! # Quantitative surplus for weighted cliques -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

private theorem pair_separate (f g : V → ℝ) :
    (∑ x,∑ i∈univ.erase x,f x*g i) = (∑ x,f x)*(∑ i,g i)-∑ x,f x*g x := by
  rw [sum_mul,←sum_sub_distrib]
  apply sum_congr rfl; intro x _
  rw [←mul_sum,←mul_sub,←univ.sum_erase_add g (mem_univ x)]; ring

private theorem pair_mass (a : V → ℝ) (total : ∑ i,a i=1) (x i : V) (hne : i≠x) :
    (∑ j∈(univ.erase x).erase i,a j)=1-a x-a i := by
  have hx := univ.sum_erase_add a (mem_univ x)
  have hi := (univ.erase x).sum_erase_add a (mem_erase.mpr ⟨hne,mem_univ i⟩)
  rw [total] at hx; linarith

private theorem local_pair (x y u v t : ℝ) (hx : 0<x) (hy : 0<y)
    (hu : 0≤u) (hv : 0≤v) (hd : 0<1-x-y) :
    (1+2*t)*(x*y) - t^2*(1-x-y) + u*y + x*v ≤
      ((x*(1-x)+u)*(y*(1-y)+v))/(1-x-y) := by
  apply (le_div_iff₀ hd).mpr
  nlinarith only [sq_nonneg (x*y-t*(1-x-y)),mul_nonneg hu hv,
    mul_nonneg (mul_nonneg hu hy.le) hx.le, mul_nonneg (mul_nonneg hv hx.le) hy.le]

private theorem local_diag (x s : ℝ) (hx : 0<x) (h : x<1) (hs : 0≤s) :
    let d := x*(1-x)+s
    d+s ≤ d*(d/x)+d^2/(1-x) ∧ x^2-x^3+2*x*s ≤ d^2/(1-x) := by
  dsimp
  constructor
  · have eq : (x*(1-x)+s)*((x*(1-x)+s)/x)+(x*(1-x)+s)^2/(1-x)
        = x*(1-x)+s+s+s^2/(x*(1-x)) := by field_simp; ring
    rw [eq]; linarith only [div_nonneg (sq_nonneg s) (mul_pos hx (sub_pos.mpr h)).le]
  · apply (le_div_iff₀ (by linarith)).mpr; nlinarith only [sq_nonneg s]

private theorem aggregate_pairs (a s : V → ℝ) (total : ∑ i,a i=1)
    (k t : ℝ) (card : (Fintype.card V:ℝ)=k+2) :
    (∑ x,∑ i∈univ.erase x, ((1+2*t)*(a x*a i)-t^2*(1-a x-a i)+s x*a i+a x*s i)) =
      (1+2*t)*(1-∑ i,a i^2)-t^2*((k+1)*k)+2*((∑ i,s i)-∑ i,a i*s i) := by
  have first := pair_separate a a
  simp only [total,mul_one,←sq] at first
  have sx := pair_separate s a
  have sy := pair_separate a s
  rw [total,mul_one] at sx; rw [total,one_mul] at sy
  conv_rhs at sx => simp only [mul_comm (s _) (a _)]
  simp only [←mul_sum] at sx sy first
  have den : (∑ x,∑ i∈univ.erase x,(1-a x-a i))=(k+1)*k := by
    have npos : 0<Fintype.card V := by
      by_contra! h; have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
      simp [Finset.univ_eq_empty] at total
    have row (x : V) : (∑ i∈univ.erase x,(1-a x-a i))=(k+1)*(1-a x)-(1-a x) := by
      have e := univ.sum_erase_add a (mem_univ x); rw [total] at e
      rw [sum_sub_distrib,sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
        Nat.cast_sub (by omega : 1≤Fintype.card V),Nat.cast_one,card]
      rw [show (∑ i∈univ.erase x,a i)=1-a x by linarith]; ring
    simp only [row,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_univ,card,total,mul_one]; ring
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,first,sx,sy] 
  have den' := den
  simp only [sum_sub_distrib] at den'
  rw [den']; ring

theorem clique_quadratic_surplus (a s : V → ℝ) (ha : ∀ i,0<a i) (hs : ∀ i,0≤s i)
    (total : ∑ i,a i=1) (k : ℕ) (hk : 0<k) (card : Fintype.card V=k+2) :
    ((k:ℝ)+1)*(∑ i,degree a s i) + cliqueGap a + (∑ i,s i*((k:ℝ)-1+2*a i)) ≤
      (k+1)*(∑ i,(degree a s i)^2/(1-a i))+
      k*(∑ x,∑ i∈univ.erase x,degree a s x*degree a s i/(1-a x-a i)) := by
  let q := ∑ i,a i^2
  let t := (1-q)/(((k:ℝ)+1)*k)
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have card' : (Fintype.card V:ℝ)=(k:ℝ)+2 := by exact_mod_cast card
  have lt1 (x : V) : a x<1 := by
    rw [←total,←univ.add_sum_erase a (mem_univ x)]
    have ne : (univ.erase x).Nonempty := card_pos.mp (by simp [card_erase_of_mem,card])
    linarith [sum_pos (fun i _ => ha i) ne]
  have hd (x i : V) (hi : i∈univ.erase x) : 0<1-a x-a i := by
    rw [←pair_mass a total x i (mem_erase.mp hi).1]
    exact sum_pos (fun j _ => ha j) (card_pos.mp (by rw [card_erase_of_mem hi,card_erase_of_mem (mem_univ _),card_univ,card]; omega))
  have p := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ.erase x) fun i hi =>
    local_pair (a x) (a i) (s x) (s i) t (ha _) (ha _) (hs _) (hs _) (hd x i hi)
  rw [aggregate_pairs a s total k t card'] at p
  have d := sum_le_sum (s := univ) fun i _ => (local_diag (a i) (s i) (ha i) (lt1 i) (hs i)).2
  change _ ≤ ∑ i, (degree a s i)^2/(1-a i) at d
  change _ ≤ ∑ x,∑ i∈univ.erase x,degree a s x*degree a s i/(1-a x-a i) at p
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left d (by positivity : 0≤(k:ℝ)+1))
    (mul_le_mul_of_nonneg_left p kp.le))
  have deg : (∑ i,degree a s i)=1-q+∑ i,s i := by
    unfold degree q; simp_rw [mul_sub,mul_one,←sq,sum_add_distrib,sum_sub_distrib,total]
  have ss : (∑ i,s i*((k:ℝ)-1+2*a i))=((k:ℝ)-1)*(∑ i,s i)+2*∑ i,a i*s i := by
    rw [mul_sum,mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  simp only [sum_add_distrib,sum_sub_distrib] 
  have xs : (∑ i,2*a i*s i)=2*∑ i,a i*s i := by simp_rw [mul_assoc,mul_sum]
  rw [deg,ss,xs]
  unfold cliqueGap; rw [card']; dsimp only; apply le_of_eq
  unfold t q
  rw [show (k:ℝ)+2-1=k+1 by ring]
  field_simp [kp.ne', (by positivity : (k:ℝ)+1≠0)]; ring

end Cover

