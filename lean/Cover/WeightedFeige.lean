/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.Matthews
import Mathlib.Tactic
/-! # Finite weighted Feige theorem for the cover-time first-step equations -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

open Real

private theorem light_degrees (a : V → ℝ) (pos : ∀ i,0<a i) (n : ℝ) (card : (Fintype.card V:ℝ)=n)
    (np : 0<n) (L : ℝ) (lp : 1<L) :
    ∃ A : Finset V,n/L≤A.card ∧ ∀ i∈A,n*(1-1/L)/(∑ j,a j)≤1/a i := by
  let T := ∑ i,a i
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by exact_mod_cast (card.trans_gt np))
  have tp : 0<T := sum_pos (fun i _ => pos _) univ_nonempty
  let m := n*(1-1/L)
  have lpos : 0<L := by linarith
  have mp : 0<m := mul_pos np (sub_pos.mpr ((div_lt_one lpos).mpr lp))
  let A := univ.filter (fun i => a i≤T/m)
  have all : (∑ i∈Aᶜ,T/m)≤∑ i∈Aᶜ,a i := by
    apply sum_le_sum; intro i hi; have h := mem_compl.mp hi
    exact le_of_lt (lt_of_not_ge (fun h' => h (mem_filter.mpr ⟨mem_univ i,h'⟩)))
  have small := sum_le_sum_of_subset_of_nonneg (subset_univ Aᶜ) (fun i _ _ => (pos i).le)
  change (∑ i∈Aᶜ,a i)≤T at small
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,div_le_iff₀ mp] at all
  have cnt : ((Aᶜ.card:ℝ))≤m := by
    apply le_of_mul_le_mul_right _ tp
    nlinarith only [all,mul_le_mul_of_nonneg_right small mp.le]
  have number := A.card_add_card_compl
  have cardSum : (A.card:ℝ)+(Aᶜ.card:ℝ)=n := by rw [←card]; exact_mod_cast number
  refine ⟨A,?_,?_⟩
  · dsimp [m] at cnt; nlinarith only [cnt,cardSum,show n*(1/L)=n/L by ring]
  · intro i hi; have e := (mem_filter.mp hi).2
    change m/T≤1/a i
    rw [div_le_div_iff₀ tp (pos i)]; nlinarith only [(le_div_iff₀ mp).mp e]


/-- Theorem 1.1(1) in finite first-step form. The initial missing set
is the whole vertex set, so the time-zero visit is removed by the
boundary equation. Loops enter through the full degrees d. -/
theorem weighted_feige (w : V → V → ℝ) (s : V → ℝ) (nn : ∀ i j,0≤w i j)
    (sym : ∀ i j,w i j=w j i) (diag : ∀ i,w i i=0) (conn : connectedWeights w)
    (loops : ∀ i,0≤s i) (size : 16≤Fintype.card V) :
    let d := fun i => edgeDegree w i+s i
    let T := ∑ i,d i
    let p := (∑ i,s i)/T
    (∃ F,coverSystem w d F) ∧ ∀ F,coverSystem w d F →
      feigeProfile (Fintype.card V:ℝ) p < ∑ x,(d x/T)*F univ x := by
  let n : ℝ := Fintype.card V
  let L := log n
  let a := edgeDegree w
  let d (i : V) := a i+s i
  let T := ∑ i,d i
  let T0 := ∑ i,a i
  let p := (∑ i,s i)/T
  let ε := 1/L
  have N : 16≤n := by dsimp [n]; exact_mod_cast size
  have np : 0<n := by linarith
  have lp : 1<L := by
    have e := log_le_log (by norm_num : (0:ℝ)<16) N
    rw [show (16:ℝ)=2^4 by norm_num,log_pow] at e
    norm_num1 at e; dsimp [L]; linarith only [e,log_two_gt_d9]
  have lpos : 0<L := by linarith
  have ep : 0<ε := one_div_pos.mpr lpos
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have ap (i : V) : 0<a i := by
    have ne : ({i}:Finset V)≠univ := by intro eq; have z := congrArg Finset.card eq; simp at z; omega
    obtain ⟨x,hx,j,_,e⟩ := conn {i} (singleton_nonempty _) ne; simp only [mem_singleton] at hx; subst x
    exact lt_of_lt_of_le e (single_le_sum (fun k _ => nn i k) (mem_univ j))
  have dp (i : V) : 0<d i := add_pos_of_pos_of_nonneg (ap i) (loops i)
  have tp : 0<T := sum_pos (fun i _ => dp i) univ_nonempty
  have t0p : 0<T0 := sum_pos (fun i _ => ap i) univ_nonempty
  have tEq : T=T0+∑ i,s i := by simp [T,d,T0,sum_add_distrib]
  have dil : 1-p=T0/T := by unfold p; field_simp; linarith
  have pp : p<1 := by linarith only [dil,div_pos t0p tp]
  let P (i j : V) := w i j/a i
  obtain ⟨A,large,light⟩ := light_degrees a ap n rfl np L lp
  obtain ⟨I,sub,weak,cardI⟩ := weakly_coupled_subset A P (fun i j => div_nonneg (nn _ _) (ap i).le)
    (fun i => by dsimp [P]; rw [←sum_div]; exact div_self (ap i).ne') ε ep
  have count : n/(L*(L+1))≤I.card := by
    apply le_trans _ cardI
    calc
      _ = ε*(n/L)/(1+ε) := by dsimp [ε]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left large ep.le) (by positivity)
  have ip : 0<I.card := by exact_mod_cast (lt_of_lt_of_le (div_pos np (mul_pos lpos (by linarith))) count)
  let probWeight (i : V) := d i/T
  let l := n/(1-p)*((L-1)/(L+1))
  obtain ⟨H,hz,hnn,he,skew⟩ := reversible_hitting w nn sym conn d dp tp
  let f (i : V) := (∑ j,d j*H j i)/T
  have pair (i : V) (hi : i∈I) (j : V) (hj : j∈I) (ne : i≠j) : l+(f j-f i)/2≤H i j := by
    have comm := weak_commute w sym nn diag d T tp H hz he i j ne (ap i) (ap j) ε ep.le (weak i hi j hj ne)
    have a1 := light i (sub hi); have a2 := light j (sub hj)
    have bound := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (show 0≤T/(2*(1+ε)) by positivity)
    have eq : T/(2*(1+ε))*(n*(1-1/L)/T0+n*(1-1/L)/T0)=l := by
      unfold l ε; rw [dil]; field_simp [tp.ne',t0p.ne',lpos.ne']; ring
    change _≤ T/(2*(1+ε))*(1/a i+1/a j) at bound
    rw [eq] at bound
    have e := skew i j; change H i j-H j i=f j-f i at e
    linarith only [bound,comm,e]
  refine ⟨cover_system_exists w nn conn d,?_⟩; intro F hF
  apply feige_from_subset n p _ lp np pp I.card ip count
  rw [mul_comm (n/(1-p)*_)]
  apply stationary_matthews w nn conn d dp probWeight f (fun i => (div_pos (dp i) tp).le)
    (by dsimp [probWeight]; rw [←sum_div]; exact div_self tp.ne') H hz hnn _ _ I (card_pos.mp ip) l pair F hF
  · intro i; dsimp [probWeight,f]; rw [sum_div]; apply sum_congr rfl; intro j _; ring
  · intro i x ne; simpa [ne] using he i x

/-- The vertex threshold depends only on the chosen error, uniformly
over all symmetric conductances and all nonnegative holding masses. -/
theorem weighted_feige_uniform (η : ℝ) (ηp : 0<η) :
    ∃ N : ℕ,∀ n : ℕ,N≤n → ∀ (w : Fin n → Fin n → ℝ) (s : Fin n → ℝ),
      (∀ i j,0≤w i j) → (∀ i j,w i j=w j i) → (∀ i,w i i=0) →
      connectedWeights w → (∀ i,0≤s i) →
      let d := fun i => edgeDegree w i+s i
      let T := ∑ i,d i
      let p := (∑ i,s i)/T
      ∀ F,coverSystem w d F →
        (1-η)*(n:ℝ)*Real.log n/(1-p) < ∑ x,(d x/T)*F univ x := by
  have lim := (feige_leading_constant (fun _ => 0) (fun _ => zero_lt_one)).comp tendsto_natCast_atTop_atTop
  have ev := lim.eventually_const_lt (show 1-η<1 by linarith)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp ev
  refine ⟨max N 16,?_⟩
  intro n hn w s nn sym diag conn loops
  let d (i : Fin n) := edgeDegree w i+s i
  let T := ∑ i,d i
  let p := (∑ i,s i)/T
  dsimp only; intro F sol
  have size : 16≤n := le_trans (le_max_right ..) hn
  have fp := (weighted_feige w s nn sym diag conn loops (by simpa using size)).2 F sol
  change feigeProfile (Fintype.card (Fin n):ℝ) p<_ at fp
  rw [Fintype.card_fin] at fp
  have np : 1<(n:ℝ) := by exact_mod_cast (by omega : 1<n)
  have a := hN n ((le_max_left ..).trans hn)
  change 1-η < (1-0)*feigeProfile n 0/((n:ℝ)*log n) at a
  rw [sub_zero,one_mul,lt_div_iff₀ (mul_pos (by linarith) (log_pos np))] at a
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have ap (i : Fin n) : 0<edgeDegree w i := by
    have ne : ({i}:Finset (Fin n))≠univ := by intro eq; have z := congrArg Finset.card eq; simp at z; omega
    obtain ⟨x,hx,j,_,e⟩ := conn {i} (singleton_nonempty _) ne; simp only [mem_singleton] at hx; subst x
    exact lt_of_lt_of_le e (single_le_sum (fun k _ => nn i k) (mem_univ j))
  have tp : 0<T := sum_pos (fun i _ => add_pos_of_pos_of_nonneg (ap i) (loops i)) univ_nonempty
  have tz := sum_pos (fun i _ => ap i) univ_nonempty
  have dil : 0<1-p := by dsimp [p]; rw [sub_pos,div_lt_one tp]; dsimp [T,d]; rw [sum_add_distrib]; linarith
  apply lt_trans _ fp
  have scale : feigeProfile n p=feigeProfile n 0/(1-p) := by unfold feigeProfile; simp only [sub_zero,div_one]; ring
  rw [scale,div_lt_div_iff_of_pos_right dil]; simpa [mul_assoc] using a

end Cover
