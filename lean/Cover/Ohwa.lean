/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.Cycle
public import Cover.Electrical
import Mathlib.Tactic
/-! # Pathwise cycle cover identity and its stationary average -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Forward boundary of the set of unvisited vertices. -/
def exits (σ : Equiv.Perm V) (S : Finset V) : Finset V :=
  S.filter (fun i => σ i∉S)

private theorem exits_erase (σ : Equiv.Perm V) (S : Finset V) (x y : V)
    (outside : x∉S) (adj : σ x=y ∨ σ y=x ∨ y=x) :
    (exits σ (S.erase y)).card ≤ (exits σ S).card := by
  by_cases hy : y∈S
  · rcases adj with next|prev|rfl
    · apply card_le_card; intro j hj
      obtain ⟨hj,hn⟩ := mem_filter.mp hj
      refine mem_filter.mpr ⟨(mem_erase.mp hj).2,?_⟩
      intro h; have ne : σ j≠y := fun eq => outside (σ.injective (eq.trans next.symm) ▸ (mem_erase.mp hj).2)
      exact hn (mem_erase.mpr ⟨ne,h⟩)
    · have ys : y∈exits σ S := mem_filter.mpr ⟨hy,prev ▸ outside⟩
      have sub : exits σ (S.erase y) ⊆ insert (σ.symm y) ((exits σ S).erase y) := by
        intro j hj; obtain ⟨h,hn⟩ := mem_filter.mp hj
        by_cases eq : σ j=y
        · exact mem_insert.mpr (.inl (by simpa using congrArg σ.symm eq))
        · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨(mem_erase.mp h).1,
            mem_filter.mpr ⟨(mem_erase.mp h).2,fun h' => hn (mem_erase.mpr ⟨eq,h'⟩)⟩⟩))
      have b := card_le_card sub
      have c := card_insert_le (σ.symm y) ((exits σ S).erase y)
      rw [card_erase_of_mem ys] at c
      have p := card_pos.mpr (show (exits σ S).Nonempty from ⟨y,ys⟩); omega
    · contradiction
  · rw [erase_eq_of_notMem hy]

/-- A finite nearest-neighbor walk with holding, starting at x and ending
with exactly S still missing. -/
inductive CycleState (σ : Equiv.Perm V) : V → Finset V → Prop
  | start (x : V) : CycleState σ x (univ.erase x)
  | step {x y : V} {S : Finset V} : CycleState σ x S →
      (σ x=y ∨ σ y=x ∨ y=x) → CycleState σ y (S.erase y)

theorem cycle_boundary (σ : Equiv.Perm V) (x : V) (S : Finset V) (walk : CycleState σ x S) :
    x∉S ∧ (exits σ S).card≤1 := by
  induction walk with
  | start x =>
    refine ⟨notMem_erase _ _,?_⟩
    have sub : exits σ (univ.erase x) ⊆ {σ.symm x} := by
      intro i hi; have h := (mem_filter.mp hi).2
      have eq : σ i=x := by simpa using h
      simpa using congrArg σ.symm eq
    simpa using card_le_card sub
  | step h adj ih => exact ⟨notMem_erase _ _,(exits_erase σ _ _ _ ih.1 adj).trans ih.2⟩

/-- Ohwa's indicator identity for every reachable path prefix, including
a held step, the initial vertex and a completed cover. -/
theorem ohwa_indicator (σ : Equiv.Perm V) (orbit : ∀ i j : V, ∃ n : ℕ,σ^[n] i=j)
    (x : V) (S : Finset V) (walk : CycleState σ x S) :
    S.card = (S.filter (fun i => σ i∈S)).card + (if S.Nonempty then 1 else 0) := by
  classical
  obtain ⟨out,atMost⟩ := cycle_boundary σ x S walk
  have part := S.card_filter_add_card_filter_not (fun i => σ i∈S)
  change _+(exits σ S).card=S.card at part
  rcases S.eq_empty_or_nonempty with rfl|hn
  · simp
  have positive : (exits σ S).Nonempty := by
    by_contra! emp; have inv (i : V) (hi : i∈S) : σ i∈S := by
      by_contra h; have z : i∈exits σ S := mem_filter.mpr ⟨hi,h⟩; simp [emp] at z
    obtain ⟨i,hi⟩ := hn; obtain ⟨n,e⟩ := orbit i x
    have closed (m : ℕ) : σ^[m] i∈S := by
      induction m with
      | zero => exact hi
      | succ m ih => rw [Function.iterate_succ_apply']; exact inv _ ih
    exact out (e ▸ closed n)
  rw [if_pos hn]; have := card_pos.mpr positive; omega

/-- Averaging the two-target hitting identities in the cyclic vertex order
converts Ohwa's alternating sum to a sum of edgewise squares. -/
theorem cycle_stationary_identity (σ : Equiv.Perm V) (π : V → ℝ) (mass : ∑ i,π i=1)
    (hit pairHit voltage : V → V → ℝ) (R : V → ℝ) (T : ℝ)
    (decompose : ∀ x e,hit x e+hit x (σ e)-2*pairHit x e=
      voltage x e*hit e (σ e)+(1-voltage x e)*hit (σ e) e)
    (forward : ∀ e,hit e (σ e)=T*R e*∑ x,π x*voltage x e)
    (backward : ∀ e,hit (σ e) e=T*R e*(1-∑ x,π x*voltage x e)) :
    (∑ x,π x*((∑ i,hit x i)-∑ e,pairHit x e)) =
      T/2*∑ e,R e*((∑ x,π x*voltage x e)^2+(1-∑ x,π x*voltage x e)^2) := by
  have row (x : V) : 2*((∑ i,hit x i)-∑ e,pairHit x e)=
      ∑ e,(voltage x e*hit e (σ e)+(1-voltage x e)*hit (σ e) e) := by
    simp_rw [←decompose,sum_sub_distrib,sum_add_distrib,←mul_sum,Equiv.sum_comp σ]; ring
  have double := sum_congr (s₁ := univ) rfl (fun x _ => congrArg (π x*·) (row x))
  have lhs : (∑ x,π x*(2*((∑ i,hit x i)-∑ e,pairHit x e)))=2*∑ x,π x*((∑ i,hit x i)-∑ e,pairHit x e) := by
    rw [mul_sum]; apply sum_congr rfl; intro x _; ring
  change (∑ x,π x*(2*_))=∑ x,π x*∑ e,_ at double
  rw [lhs] at double
  conv_rhs at double => simp only [mul_sum]; rw [sum_comm]
  have edge (e : V) :
      (∑ x,π x*(voltage x e*hit e (σ e)+(1-voltage x e)*hit (σ e) e))=
        T*(R e*((∑ x,π x*voltage x e)^2+(1-∑ x,π x*voltage x e)^2)) := by
    simp only [mul_add,←mul_assoc,sum_add_distrib,←sum_mul,mul_sub,mul_one,sum_sub_distrib,mass,forward,backward]; ring
  simp_rw [edge,←mul_sum] at double; linarith

end Cover

