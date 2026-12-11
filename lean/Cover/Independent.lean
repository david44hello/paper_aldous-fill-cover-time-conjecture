/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
/-! # Independent sets for weakly coupled pairs of a stochastic kernel -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def closedNbrs (A : Finset V) (E : V → V → Prop) [DecidableRel E] (x : V) : Finset V :=
  A.filter (fun y => y=x ∨ E x y)

/-- Greedy Caro--Wei on an induced vertex set. Removing the closed
neighborhood of a minimum-degree vertex costs at most one unit of
reciprocal-degree potential. -/
theorem caro_wei (A : Finset V) (E : V → V → Prop) [DecidableRel E]
    (sym : ∀ x y,E x y → E y x) :
    ∃ I : Finset V, I⊆A ∧ (∀ x∈I,∀ y∈I,x≠y → ¬E x y) ∧
      (∑ x∈A,1/((closedNbrs A E x).card:ℝ))≤I.card := by
  classical
  refine strongInductionOn A ?_
  intro A ih
  rcases A.eq_empty_or_nonempty with rfl|hn
  · exact ⟨∅,by simp,by simp,by simp⟩
  obtain ⟨v,hv,minimal⟩ := A.exists_min_image (fun x => (closedNbrs A E x).card) hn
  let N := closedNbrs A E v
  let B := A \ N
  have vN : v∈N := mem_filter.mpr ⟨hv,Or.inl rfl⟩
  have sub : N⊆A := filter_subset _ _
  have Bs : B⊂A := Finset.ssubset_iff_of_subset (sdiff_subset) |>.mpr ⟨v,hv,fun h => (mem_sdiff.mp h).2 vN⟩
  obtain ⟨I,ins,ind,card⟩ := ih B Bs
  have vI : v∉I := fun h => (mem_sdiff.mp (ins h)).2 vN
  have no (x : V) (hx : x∈I) : ¬E v x := fun e => (mem_sdiff.mp (ins hx)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (ins hx)).1,Or.inr e⟩)
  refine ⟨insert v I,insert_subset hv (ins.trans sdiff_subset),?_,?_⟩
  · intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|h; rcases mem_insert.mp hy with rfl|h'
    · contradiction
    · exact no _ h'
    · rcases mem_insert.mp hy with rfl|h'
      · exact fun e => no _ h (sym _ _ e)
      · exact ind x h y h' ne
  · have np : (0:ℝ)<N.card := by exact_mod_cast card_pos.mpr (show N.Nonempty from ⟨v,vN⟩)
    have cut : (∑ x∈N,1/((closedNbrs A E x).card:ℝ))≤1 := by
      calc
        _ ≤ ∑ _x∈N,1/(N.card:ℝ) := sum_le_sum fun i hi => one_div_le_one_div_of_le np (by exact_mod_cast minimal i (sub hi))
        _ = _ := by simp [nsmul_eq_mul,np.ne']
    have rest := sum_le_sum (s := B) (fun x hx => (show 1/((closedNbrs A E x).card:ℝ)≤1/((closedNbrs B E x).card:ℝ) by
      apply one_div_le_one_div_of_le
      · exact_mod_cast card_pos.mpr (show (closedNbrs B E x).Nonempty from ⟨x,mem_filter.mpr ⟨hx,Or.inl rfl⟩⟩)
      · exact_mod_cast card_le_card (Finset.filter_subset_filter _ (show B⊆A from sdiff_subset))))
    have split := sum_sdiff sub (f := fun x => 1/((closedNbrs A E x).card:ℝ))
    change (∑ x∈B,_)+_= _ at split
    rw [card_insert_of_notMem vI,Nat.cast_succ,←split]
    linarith

theorem weakly_coupled_subset (A : Finset V) (P : V → V → ℝ) (pos : ∀ i j,0≤P i j)
    (rows : ∀ i,∑ j,P i j=1) (ε : ℝ) (ep : 0<ε) :
    ∃ I : Finset V, I⊆A ∧ (∀ i∈I,∀ j∈I,i≠j → P i j*P j i≤ε^2) ∧
      ε*A.card/(1+ε) ≤ I.card := by
  classical
  let E (i j : V) := i≠j ∧ ε^2<P i j*P j i
  have sym (x y : V) (h : E x y) : E y x := ⟨h.1.symm,by rw [mul_comm]; exact h.2⟩
  obtain ⟨I,sub,good,lo⟩ := caro_wei A E sym
  refine ⟨I,sub,fun i hi j hj ne => le_of_not_gt (fun h => good i hi j hj ne ⟨ne,h⟩),?_⟩
  rcases A.eq_empty_or_nonempty with rfl|hn
  · simp
  let c (i : V) : ℝ := (closedNbrs A E i).card
  have cp (i : V) (hi : i∈A) : 0<c i := by
    dsimp [c]
    exact_mod_cast card_pos.mpr (show (closedNbrs A E i).Nonempty from ⟨i,mem_filter.mpr ⟨hi,Or.inl rfl⟩⟩)
  have row (i : V) (hi : i∈A) : (2*ε)*(c i-1) ≤ ∑ j∈A,(P i j+P j i) := by
    let S := (closedNbrs A E i).erase i
    have count : (S.card:ℝ)=c i-1 := by
      have h := card_erase_add_one (s := closedNbrs A E i) (a := i) (mem_filter.mpr ⟨hi,Or.inl rfl⟩)
      apply eq_sub_of_add_eq; dsimp only [S,c]; exact_mod_cast h
    calc
      _ = ∑ _j∈S,2*ε := by simp [nsmul_eq_mul,count,mul_comm]
      _ ≤ ∑ j∈S,(P i j+P j i) := by
        apply sum_le_sum; intro j hj
        have h := (mem_filter.mp (mem_erase.mp hj).2).2.resolve_left (mem_erase.mp hj).1
        have lt := h.2
        nlinarith only [sq_nonneg (P i j-P j i),lt,pos i j,pos j i,ep]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((erase_subset ..).trans (filter_subset _ _)) (fun j _ _ => add_nonneg (pos i j) (pos j i))
  have pe := sum_le_sum (s := A) row
  have half : (∑ i∈A,∑ j∈A,P i j) ≤ (A.card:ℝ) := by
    calc
      _ ≤ ∑ i∈A,∑ j,P i j := sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => pos _ _)
      _ = _ := by simp [rows]
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at pe
  rw [sum_comm (f := fun i j => P j i)] at pe
  have cs := sq_sum_div_le_sum_sq_div A (fun _ => (1:ℝ)) cp
  simp only [sum_const,nsmul_eq_mul,mul_one,one_pow] at cs
  have sumPos := sum_pos (fun i hi => cp i hi) hn
  have C := (div_le_iff₀ sumPos).mp cs
  have mpos : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr hn
  apply le_trans _ lo
  rw [div_le_iff₀ (by positivity)]
  change _≤(∑ x∈A,1/c x)*_
  have upper : ε*(∑ i∈A,c i) ≤ (A.card:ℝ)*(1+ε) := by linarith only [pe,half]
  have inv := sum_pos (s := A) (fun i hi => one_div_pos.mpr (cp i hi)) hn
  have p := mul_le_mul_of_nonneg_left C ep.le
  have q := mul_le_mul_of_nonneg_left upper inv.le
  apply (le_of_mul_le_mul_left (a := (A.card:ℝ)) _ mpos)
  nlinarith only [p,q]

end Cover

