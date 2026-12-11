/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.CycleDirichlet
import Mathlib.Tactic
/-! # The weighted cycle cover minimum from the physical first-step system -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The missing-set Bellman system after moving the diagonal holding
term to the left. d is the full degree including holding conductance. -/
def cycleSystem (σ : Equiv.Perm V) (r d : V → ℝ) (F : Finset V → V → ℝ) : Prop :=
  (∀ x,F ∅ x=0) ∧ ∀ S : Finset V, S.Nonempty → ∀ x,CycleState σ x S →
    (F S x-F (S.erase (σ x)) (σ x))/r x+
    (F S x-F (S.erase (σ.symm x)) (σ.symm x))/r (σ.symm x)=d x

def arcWait (σ : Equiv.Perm V) (H J : V → V → ℝ) (S : Finset V) (x : V) : ℝ :=
  (∑ i∈S,H x i)-∑ i∈S.filter (fun i => σ i∈S),J x i

private theorem arc_erase (σ : Equiv.Perm V) (H J : V → V → ℝ) (hz : ∀ i,H i i=0)
    (jz : ∀ i,J i i=0 ∧ J (σ i) i=0) (S : Finset V) (y : V) :
    arcWait σ H J (S.erase y) y=arcWait σ H J S y := by
  unfold arcWait
  congr 1
  · by_cases h : y∈S
    · simpa [hz] using S.sum_erase_add (H y) h
    · rw [erase_eq_of_notMem h]
  · simp only [sum_filter]; by_cases h : y∈S
    · rw [←S.sum_erase_add (fun i => if σ i∈S then J y i else 0) h]
      simp only [(jz y).1,ite_self,add_zero]
      apply sum_congr rfl; intro i hi; by_cases e : σ i=y
      · rw [←e,(jz i).2]; simp
      · simp [mem_erase,e]
    · rw [erase_eq_of_notMem h]

private theorem lap_sum {I : Type*} (σ : Equiv.Perm V) (r : V → ℝ)
    (f : V → I → ℝ) (B : Finset I) (x : V) :
    cycleLap σ r (fun y => ∑ i∈B,f y i) x = ∑ i∈B,cycleLap σ r (fun y => f y i) x := by
  simp only [cycleLap,sum_sub_distrib,←sum_div]

theorem arc_bellman (σ : Equiv.Perm V) (orbit : ∀ i j : V, ∃ n : ℕ,σ^[n] i=j)
    (r d : V → ℝ) (H J : V → V → ℝ) (hz : ∀ a,H a a=0)
    (hp : ∀ a x,x≠a → cycleLap σ r (fun i => H i a) x=d x)
    (jz : ∀ a,J a a=0 ∧ J (σ a) a=0)
    (jp : ∀ a x,x≠a → x≠σ a → cycleLap σ r (fun i => J i a) x=d x) :
    cycleSystem σ r d (arcWait σ H J) := by
  refine ⟨fun x => by simp [arcWait],?_⟩
  intro S hn x walk
  simp only [arc_erase σ H J hz jz]
  let edges := S.filter (fun i => σ i∈S)
  have out := (cycle_boundary σ x S walk).1
  have sLap := lap_sum σ r H S x
  have eLap := lap_sum σ r J edges x
  rw [sum_congr rfl (fun i hi => hp i x (fun e => out (e ▸ hi))),sum_const,nsmul_eq_mul] at sLap
  rw [sum_congr rfl (fun i hi => jp i x (fun e => out (e ▸ (mem_filter.mp hi).1))
    (fun e => out (e ▸ (mem_filter.mp hi).2))),sum_const,nsmul_eq_mul] at eLap
  have count := ohwa_indicator σ orbit x S walk; rw [if_pos hn] at count
  have rc : (S.card:ℝ)=(edges.card:ℝ)+1 := by exact_mod_cast count
  dsimp only [edges] at eLap rc
  unfold cycleLap at sLap eLap; unfold arcWait
  change (_-(_-_))/_+(_-(_-_))/_=_
  linear_combination (norm := ring_nf) sLap-eLap+d x*rc

private theorem zero_if_harmonic (σ : Equiv.Perm V) (orbit : ∀ i j : V, ∃ n : ℕ,σ^[n] i=j)
    (r f : V → ℝ) (hr : ∀ i,0<r i) (b : V) (hb : f b=0)
    (harm : ∀ i,f i≠0 → cycleLap σ r f i=0) : ∀ i,f i=0 := by
  have energy : ∑ i,(f i-f (σ i))^2/r i=0 := by
    have vanish (i : V) : f i*cycleLap σ r f i=0 := by
      by_cases h : f i=0 <;> simp [h,harm]
    have all := sum_eq_zero (s := univ) (fun i _ => vanish i)
    unfold cycleLap at all; simp only [mul_sub,sum_sub_distrib] at all
    rw [←Equiv.sum_comp σ (fun i => f i*((f (σ.symm i)-f i)/r (σ.symm i)))] at all
    simp only [Equiv.symm_apply_apply,←sum_sub_distrib] at all
    convert all using 1; apply sum_congr rfl; intro i _; ring
  have edge (i : V) : f (σ i)=f i := by
    have h := (sum_eq_zero_iff_of_nonneg (fun j _ => div_nonneg (sq_nonneg _) (hr j).le)).mp energy i (mem_univ i)
    have z := (div_eq_zero_iff.mp h).resolve_right (hr i).ne'; nlinarith
  intro i; obtain ⟨n,eq⟩ := orbit b i
  have val (m : ℕ) : f (σ^[m] b)=0 := by
    induction m with
    | zero => exact hb
    | succ m ih => rw [Function.iterate_succ_apply',edge,ih]
  simpa [eq] using val n

theorem cycle_bellman_unique (σ : Equiv.Perm V) (orbit : ∀ i j : V, ∃ n : ℕ,σ^[n] i=j)
    (r d : V → ℝ) (hr : ∀ i,0<r i) (F G : Finset V → V → ℝ)
    (hF : cycleSystem σ r d F) (hG : cycleSystem σ r d G) :
    ∀ S : Finset V, ∀ x,CycleState σ x S → F S x=G S x := by
  classical
  intro S; refine strongInductionOn S ?_
  intro S ih
  rcases S.eq_empty_or_nonempty with rfl|hn
  · intro x _; rw [hF.1,hG.1]
  let f (i : V) := if CycleState σ i S then F S i-G S i else 0
  obtain ⟨b,hb⟩ := hn
  have hn : S.Nonempty := ⟨b,hb⟩
  have base : f b=0 := if_neg (fun h => (cycle_boundary σ b S h).1 hb)
  have harmonic (i : V) (nz : f i≠0) : cycleLap σ r f i=0 := by
    have walk : CycleState σ i S := by by_contra no; exact nz (if_neg no)
    have eq (j : V) (step : σ i=j ∨ σ j=i ∨ j=i) :
        f j=F (S.erase j) j-G (S.erase j) j := by
      have w := CycleState.step walk step
      by_cases hj : j∈S
      · have diff := ih (S.erase j) (erase_ssubset hj) j w
        simp [f,diff,show ¬CycleState σ j S from fun h => (cycle_boundary σ j S h).1 hj]
      · rw [erase_eq_of_notMem hj] at w ⊢; simp [f,w]
    unfold cycleLap
    rw [eq (σ i) (.inl rfl),eq (σ.symm i) (.inr (.inl (σ.apply_symm_apply i)))]
    dsimp only [f]; rw [if_pos walk]
    linear_combination (norm := ring_nf) hF.2 S hn i walk-hG.2 S hn i walk
  intro x wx; have e := zero_if_harmonic σ orbit r f hr b base harmonic x
  simpa [f,wx,sub_eq_zero] using e

/-- Finite first-step formulation of the weighted cycle theorem. There
is a solution and every solution gives the stated bound when averaged
with the physical stationary degrees. -/
theorem cycle_cover_minimum (σ : Equiv.Perm V) (orbit : ∀ i j : V, ∃ n : ℕ,σ^[n] i=j)
    (r d : V → ℝ) (hr : ∀ i,0<r i) (hd : ∀ i,0<d i) (size : 3≤Fintype.card V) :
    (∃ F,cycleSystem σ r d F) ∧ ∀ F,cycleSystem σ r d F →
      (∑ i,d i)/(2*∑ i,1/r i)*((Fintype.card V:ℝ)*(Fintype.card V-1)/2) ≤
        ∑ x,(d x/(∑ i,d i))*F (univ.erase x) x := by
  obtain ⟨H,J,hz,hp,jz,jp,lo⟩ := cycle_hitting_data σ orbit r d hr hd size
  have sys := arc_bellman σ orbit r d H J hz hp jz jp
  refine ⟨⟨_,sys⟩,?_⟩
  intro F hF
  have eq (x : V) : F (univ.erase x) x=(∑ i,H x i)-∑ i,J x i := by
    rw [cycle_bellman_unique σ orbit r d hr F _ hF sys _ x (.start x),arc_erase σ H J hz jz univ x]
    simp [arcWait]
  simpa only [eq] using lo

end Cover

