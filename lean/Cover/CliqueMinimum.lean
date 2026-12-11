/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.Surplus
import Mathlib.Tactic
/-! # Sharp quantitative lower bound for the rank-one stationary cover cost -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem clique_cover_lower (a s : V → ℝ) (ha : ∀ i,0<a i) (hs : ∀ i,0≤s i)
    (total : ∑ i,a i=1) (k : ℕ) (hk : 0<k) (card : Fintype.card V=k+2) :
    let H := (harmonic k:ℝ)
    (H*cliqueGap a + ∑ i,s i*(1+((k:ℝ)-1+2*a i)*H))/(∑ i,degree a s i) ≤
      cliqueCost a s - ((k:ℝ)+1)*(harmonic (k+1):ℝ) := by
  let H := (harmonic k:ℝ)
  let D := degree a s
  let T := ∑ i,D i
  have H0 : 0≤H := by dsimp [H]; exact_mod_cast (show 0≤harmonic k by unfold harmonic; positivity)
  have K : (0:ℝ)<k+1 := by positivity
  have set1 (x : V) : (univ.erase x).card=k+1 := by simp [card_erase_of_mem,card]
  have mass1 (x : V) : (∑ j∈univ.erase x,a j)=1-a x := by
    have e := univ.sum_erase_add a (mem_univ x); rw [total] at e; linarith
  have pos1 (x : V) : 0<1-a x := by
    rw [←mass1]; apply sum_pos (fun j _ => ha j); apply card_pos.mp; rw [set1]; omega
  have dp (x : V) : 0<D x := add_pos_of_pos_of_nonneg (mul_pos (ha x) (pos1 x)) (hs x)
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have tp : 0<T := sum_pos (fun i _ => dp i) univ_nonempty
  have recH : ((k:ℝ)+1)*(harmonic (k+1):ℝ)=((k:ℝ)+1)*H+1 := by
    rw [harmonic_succ]; push_cast; dsimp [H]; field_simp
  have bound1 (x : V) :
      (1+((k:ℝ)+1)*H)/(1-a x) ≤ coupon a ((univ.erase x).erase x) := by
    rw [erase_eq_of_notMem (notMem_erase x univ),div_le_iff₀ (pos1 x)]
    have e := coupon_harmonic a ha (univ.erase x)
    rw [set1,mass1,Nat.cast_add,Nat.cast_one,recH] at e; linarith
  have bound2 (x i : V) (hi : i∈univ.erase x) :
      (k:ℝ)*H/(1-a x-a i) ≤ coupon a ((univ.erase x).erase i) := by
    let S := (univ.erase x).erase i
    have sc : S.card=k := by dsimp [S]; rw [card_erase_of_mem hi,set1]; omega
    have mass : (∑ j∈S,a j)=1-a x-a i := by
      have e := (univ.erase x).sum_erase_add a hi; rw [mass1] at e; dsimp [S]; linarith
    have mp := sum_pos (s := S) (fun j _ => ha j) (card_pos.mp (sc ▸ hk))
    have e := coupon_harmonic a ha S; rw [sc,mass] at e; rw [mass] at mp
    rw [div_le_iff₀ mp,mul_comm (coupon ..)]; exact e
  have row (x : V) :
      D x+s x+H*(((k:ℝ)+1)*(D x^2/(1-a x))+
          k*∑ i∈univ.erase x,D x*D i/(1-a x-a i)) ≤
        D x*(D x/a x)+∑ i,D x*D i*coupon a ((univ.erase x).erase i) := by
    have base : D x+s x ≤ D x*(D x/a x)+D x^2/(1-a x) := by
      have eq : D x*(D x/a x)+D x^2/(1-a x) = D x+s x+(s x)^2/(a x*(1-a x)) := by
        dsimp [D,degree]; field_simp [(ha x).ne',(pos1 x).ne']; ring
      rw [eq]; linarith only [div_nonneg (sq_nonneg (s x)) (mul_pos (ha x) (pos1 x)).le]
    have diag := mul_le_mul_of_nonneg_left (bound1 x) (sq_nonneg (D x))
    have off := sum_le_sum (s := univ.erase x) fun i hi =>
      mul_le_mul_of_nonneg_left (bound2 x i hi) (mul_pos (dp x) (dp i)).le
    have offeq : (∑ i∈univ.erase x,D x*D i*((k:ℝ)*H/(1-a x-a i))) =
        ((k:ℝ)*H)*(∑ i∈univ.erase x,D x*D i/(1-a x-a i)) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [offeq] at off
    rw [←univ.add_sum_erase (fun i => D x*D i*coupon a ((univ.erase x).erase i)) (mem_univ x)]
    linear_combination (norm := ring_nf) base + diag + off <;> norm_num
  have cost := stationary_cost_identity a s ha (by omega) tp.ne'
  have lower := sum_le_sum (s := univ) fun x _ => row x
  rw [←cost] at lower
  have quad := clique_quadratic_surplus a s ha hs total k hk card
  simp only [sum_add_distrib,←mul_sum] at lower
  have loops : (∑ i,s i*(1+((k:ℝ)-1+2*a i)*H)) =
      (∑ i,s i)+H*(∑ i,s i*((k:ℝ)-1+2*a i)) := by
    rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  change (H*cliqueGap a+_)/T ≤ _-_
  rw [loops,recH,div_le_iff₀ tp]
  dsimp only [D,T] at *
  nlinarith only [lower,mul_le_mul_of_nonneg_left quad H0]

theorem clique_cover_uniform (k : ℕ) (card : Fintype.card V=k+2) :
    cliqueCost (fun _ : V => 1/((k:ℝ)+2)) (fun _ => 0) =
      ((k:ℝ)+1)*(harmonic (k+1):ℝ) := by
  let c := 1/((k:ℝ)+2)
  let a := fun _ : V => c
  let s := fun _ : V => (0:ℝ)
  have cp : 0<c := by dsimp [c]; positivity
  have cn : (Fintype.card V:ℝ)=(k:ℝ)+2 := by exact_mod_cast card
  have total : ∑ i,a i=1 := by simp [a,c,cn,nsmul_eq_mul]; field_simp
  have toll (i : V) : degree a s i/a i=1-c := by dsimp [degree,a,s]; field_simp; ring
  have wait (x : V) : rankWait a (fun i => degree a s i/a i) (univ.erase x) x =
      ((k:ℝ)+1)*(harmonic (k+1):ℝ) := by
    let S := univ.erase x
    have sc : S.card=k+1 := by simp [S,card_erase_of_mem,card]
    have ne : S.Nonempty := card_pos.mp (by rw [sc]; omega)
    have eq := coupon_first_step a (fun _ => cp) total S
    rw [if_pos ne] at eq
    have exactWait := uniform_rank_cost (k+1) c cp S sc
    change coupon a S=_ at exactWait
    change rankWait a _ S x=_
    simp only [rankWait,ne,if_true,toll]
    have scale : (∑ i,a i*(1-c)*coupon a (S.erase i))=(1-c)*∑ i,a i*coupon a (S.erase i) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [scale,show (1-c)+(1-c)*∑ i,a i*coupon a (S.erase i)=(1-c)*coupon a S by rw [eq]; ring,exactWait]
    dsimp [c]; field_simp; ring
  change cliqueCost a s=_
  unfold cliqueCost; simp_rw [wait]; rw [←sum_mul]
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have c1 : c<1 := by dsimp [c]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have tp : 0<∑ i,degree a s i := sum_pos (fun _ _ => by simpa [degree,a,s] using mul_pos cp (sub_pos.mpr c1)) univ_nonempty
  field_simp

theorem clique_cover_minimum (a s : V → ℝ) (ha : ∀ i,0<a i) (hs : ∀ i,0≤s i)
    (total : ∑ i,a i=1) (k : ℕ) (hk : 0<k) (card : Fintype.card V=k+2) :
    ((k:ℝ)+1)*(harmonic (k+1):ℝ) ≤ cliqueCost a s ∧
    (cliqueCost a s=((k:ℝ)+1)*(harmonic (k+1):ℝ) ↔
      (∀ i,a i=1/(Fintype.card V:ℝ)) ∧ ∀ i,s i=0) := by
  have size : 3≤Fintype.card V := by omega
  have ⟨gap,uniform⟩ := clique_gap_nonneg a ha total size
  have H : 0<(harmonic k:ℝ) := by
    exact_mod_cast (show 0<harmonic k by
      unfold harmonic; exact sum_pos (fun i _ => by positivity) (Finset.nonempty_range_iff.mpr hk.ne'))
  have K : 1≤(k:ℝ) := by exact_mod_cast hk
  have weight (i : V) : 0<1+((k:ℝ)-1+2*a i)*(harmonic k:ℝ) := by positivity [sub_nonneg.mpr K,ha i]
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have tp : 0<∑ i,degree a s i := by
    apply sum_pos _ univ_nonempty; intro i _
    have less : a i<1 := by
      have e := univ.sum_erase_add a (mem_univ i); rw [total] at e
      have ne : (univ.erase i).Nonempty := card_pos.mp (by simp [card_erase_of_mem,card])
      linarith [sum_pos (fun j _ => ha j) ne]
    exact add_pos_of_pos_of_nonneg (mul_pos (ha i) (sub_pos.mpr less)) (hs i)
  have non (i : V) := mul_nonneg (hs i) (weight i).le
  have loop := sum_nonneg (s := univ) fun i _ => non i
  have p := clique_cover_lower a s ha hs total k hk card
  dsimp only at p
  have low := (div_le_iff₀ tp).mp p
  refine ⟨by nlinarith only [low,loop,mul_nonneg H.le gap,tp],⟨?_,?_⟩⟩
  · intro e; rw [e,sub_self,zero_mul] at low
    have gz : cliqueGap a=0 := by nlinarith only [low,loop,mul_nonneg H.le gap,H,gap]
    refine ⟨uniform.mp gz,?_⟩; intro i
    have l := single_le_sum (fun j _ => non j) (mem_univ i)
    by_contra ne; have := mul_pos (lt_of_le_of_ne (hs i) (Ne.symm ne)) (weight i)
    nlinarith only [this,l,low,mul_nonneg H.le gap]
  · rintro ⟨eq,s0⟩
    have cn : (Fintype.card V:ℝ)=(k:ℝ)+2 := by exact_mod_cast card
    rw [funext eq,funext s0,cn]; exact clique_cover_uniform k card

end Cover
