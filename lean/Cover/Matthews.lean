/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.Hitting
public import Cover.Feige
import Mathlib.Tactic
/-! # Stationary Matthews bound by comparison of finite cover equations -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def targetFloor (H : V → V → ℝ) (f : V → ℝ) (l : ℝ) (S : Finset V) (x : V) : ℝ :=
  if S.Nonempty then (∑ i∈S,(H x i-f i/2))/S.card+((harmonic S.card:ℝ)-1)*l else 0

private theorem erase_floor (H : V → V → ℝ) (f : V → ℝ) (l : ℝ)
    (hz : ∀ i,H i i=0) (fnn : ∀ i,0≤f i) (S : Finset V) (y : V) (hy : y∈S)
    (pair : ∀ i∈S,i≠y → l+(f i-f y)/2 ≤ H y i) :
    targetFloor H f l S y≤targetFloor H f l (S.erase y) y := by
  let B := S.erase y
  have hn : S.Nonempty := ⟨y,hy⟩
  rcases B.eq_empty_or_nonempty with b0|bn
  · have e : S={y} := by rw [←insert_erase hy,show S.erase y=∅ from b0]; rfl
    simp [e,targetFloor,hz,harmonic_succ,harmonic_zero]; linarith [fnn y]
  have bp : (0:ℝ)<B.card := by exact_mod_cast card_pos.mpr bn
  have m : S.card=B.card+1 := (card_erase_add_one hy).symm
  let v (i : V) := H y i-f i/2
  have b := sum_le_sum (s := B) fun i hi =>
    (show l-f y/2 ≤ v i by have e := pair i (mem_erase.mp hi).2 (mem_erase.mp hi).1; dsimp [v]; linarith)
  simp only [sum_const,nsmul_eq_mul] at b
  have eq := S.sum_erase_add v hy
  have vy : v y= -f y/2 := by simp [v,hz]; ring
  rw [vy] at eq
  change (∑ i∈B,v i)+_=_ at eq
  simp only [targetFloor,hn,show (S.erase y).Nonempty from bn,ite_true]
  change (∑ i∈S,v i)/_+_ ≤ (∑ i∈B,v i)/(B.card:ℝ)+((harmonic B.card:ℝ)-1)*l
  rw [←eq,m,harmonic_succ]; push_cast
  field_simp; nlinarith only [b]

private theorem floor_lap (w H : V → V → ℝ) (d f : V → ℝ) (l : ℝ)
    (hit : ∀ i x,x≠i → laplace w (fun j => H j i) x=d x) (S : Finset V) (hn : S.Nonempty)
    (x : V) (hx : x∉S) : laplace w (targetFloor H f l S) x=d x := by
  have diff (j : V) : targetFloor H f l S x-targetFloor H f l S j =
      (∑ i∈S,(H x i-H j i))/S.card := by
    simp only [targetFloor,if_pos hn,sum_sub_distrib]; ring
  have e (j : V) : w x j*((∑ i∈S,(H x i-H j i))/S.card)=
      (∑ i∈S,w x j*(H x i-H j i))/S.card := by rw [←mul_sum]; ring
  unfold laplace; simp only [diff,e,←sum_div]; rw [sum_comm]
  have ne : (S.card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr hn).ne'
  change (∑ i∈S,laplace w (fun j => H j i) x)/(S.card:ℝ)=_
  rw [sum_congr rfl (fun i hi => hit i x (fun e => hx (e ▸ hi))),sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ ne]

theorem stationary_matthews (w : V → V → ℝ) (nn : ∀ i j,0≤w i j) (conn : connectedWeights w)
    (d : V → ℝ) (hd : ∀ i,0<d i) (π f : V → ℝ) (pnn : ∀ i,0≤π i) (pm : ∑ i,π i=1)
    (H : V → V → ℝ) (hz : ∀ i,H i i=0) (hnn : ∀ x i,0≤H x i)
    (avg : ∀ i,∑ x,π x*H x i=f i) (hit : ∀ i x,x≠i → laplace w (fun j => H j i) x=d x)
    (I : Finset V) (ine : I.Nonempty) (l : ℝ)
    (pair : ∀ x∈I,∀ y∈I,x≠y → l+(f y-f x)/2≤H x y)
    (F : Finset V → V → ℝ) (sol : coverSystem w d F) :
    ((harmonic I.card:ℝ)-1)*l ≤ ∑ x,π x*F univ x := by
  have fnn (i : V) : 0≤f i := by rw [←avg]; exact sum_nonneg fun j _ => mul_nonneg (pnn _) (hnn _ _)
  let U (S : Finset V) := targetFloor H f l (S∩I)
  have bd (S : Finset V) (x : V) (hx : x∈S) : U S x≤U (S.erase x) x := by
    have e : S.erase x ∩ I=(S∩I).erase x := by ext i; simp only [mem_erase,mem_inter]; tauto
    dsimp [U]; rw [e]; by_cases h : x∈I
    · exact erase_floor H f l hz fnn _ x (mem_inter.mpr ⟨hx,h⟩)
        (fun i hi ne => pair x h i (mem_inter.mp hi).2 ne.symm)
    · rw [erase_eq_of_notMem (by simp [h] : x∉S∩I)]
  have sub (S : Finset V) (_ : S.Nonempty) (x : V) (hx : x∉S) : laplace w (U S) x≤d x := by
    rcases (S∩I).eq_empty_or_nonempty with h|h
    · simpa [U,h,targetFloor,laplace] using (hd x).le
    · exact (floor_lap w H d f l hit _ h _ (fun hi => hx (mem_inter.mp hi).1)).le
  have lower := cover_comparison w nn conn d F U sol (fun i => by simp [U,targetFloor]) bd sub univ
  apply le_trans _ (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (lower i) (pnn i))
  have cols (i : V) : (∑ x,π x*(H x i-f i/2))=f i/2 := by
    simp only [mul_sub,sum_sub_distrib,avg,←sum_mul,pm,one_mul]; ring
  simp only [U,univ_inter,targetFloor,if_pos ine,mul_add,sum_add_distrib,←sum_mul,pm,one_mul,
    ←mul_div_assoc,←sum_div,mul_sum]
  rw [sum_comm, sum_congr rfl (fun i _ => cols i)]
  linarith only [div_nonneg (sum_nonneg (s := I) (fun i _ => div_nonneg (fnn i) (by norm_num : (0:ℝ)≤2))) (Nat.cast_nonneg (α := ℝ) I.card)]

end Cover

