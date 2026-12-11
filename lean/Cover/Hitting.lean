/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.Dirichlet
public import Cover.Shorting
import Mathlib.Tactic
/-! # Reversible hitting times, stationary bias and weak-pair commute bounds -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- H(x,y) is the grounded hitting cost and f(y) its stationary mean.
The skew part of H is exactly a potential difference. -/
theorem reversible_hitting (w : V → V → ℝ) (nn : ∀ i j,0≤w i j) (sym : ∀ i j,w i j=w j i)
    (conn : connectedWeights w) (d : V → ℝ) (hd : ∀ i,0<d i) (tp : 0<∑ i,d i) :
    ∃ H : V → V → ℝ, (∀ i,H i i=0) ∧ (∀ x y,0≤H x y) ∧
      (∀ b x,laplace w (fun i => H i b) x=d x-(if x=b then ∑ i,d i else 0)) ∧
      ∀ x y,H x y-H y x =
        (∑ i,d i*H i y)/(∑ i,d i)-(∑ i,d i*H i x)/(∑ i,d i) := by
  have one (b : V) := dirichlet_solve w nn conn {b} (singleton_nonempty b) d (fun _ => 0)
  choose h z eq using one
  have base (b : V) := z b b (mem_singleton_self b)
  have pos (b i : V) : 0≤h b i := by
    have low := maximum_principle w nn conn {b} (singleton_nonempty b) (fun j => -h b j)
      (fun j hj => by simp [z b j hj])
      (fun j hj => by have e := laplace_linear w (h b) (h b) (-1) 0 0 j
                      simp [eq b j hj] at e; linarith [hd j])
    linarith [low i]
  have lap (b x : V) : laplace w (h b) x=d x-(if x=b then ∑ i,d i else 0) := by
    by_cases xb : x=b
    · subst x
      have reci := dirichlet_reciprocity w sym (fun _ => 1) (h b)
      simp [laplace] at reci
      have sum0 : ∑ i,laplace w (h b) i=0 := reci
      rw [←univ.add_sum_erase _ (mem_univ b)] at sum0
      have rest : (∑ i∈univ.erase b,laplace w (h b) i)=(∑ i∈univ.erase b,d i) := by
        apply sum_congr rfl; intro i hi; exact eq b i (by simpa using (mem_erase.mp hi).1)
      rw [rest] at sum0
      have total := univ.sum_erase_add d (mem_univ b); simp only [ite_true]; linarith
    · simpa [xb] using eq b x (by simpa using xb)
  refine ⟨fun x y => h y x,base,fun x y => pos y x,lap,?_⟩
  intro x y
  have reci := dirichlet_reciprocity w sym (h x) (h y)
  simp only [lap,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at reci
  field_simp [tp.ne']
  simp_rw [mul_comm (d _) (h _ _)]
  linarith only [reci]

theorem weak_commute (w : V → V → ℝ) (sym : ∀ i j,w i j=w j i)
    (nn : ∀ i j,0≤w i j) (diag : ∀ i,w i i=0) (d : V → ℝ)
    (T : ℝ) (tp : 0<T) (H : V → V → ℝ) (hz : ∀ i,H i i=0)
    (lap : ∀ b x,laplace w (fun i => H i b) x=d x-(if x=b then T else 0))
    (a b : V) (ab : a≠b) (da : 0<edgeDegree w a) (db : 0<edgeDegree w b)
    (ε : ℝ) (eps : 0≤ε)
    (weak : (w a b/edgeDegree w a)*(w b a/edgeDegree w b)≤ε^2) :
    T/(2*(1+ε))*(1/edgeDegree w a+1/edgeDegree w b) ≤ (H a b+H b a)/2 := by
  let u (i : V) := (H i b-H i a)/T
  have cur (i : V) : laplace w u i=(if i=a then 1 else 0)-(if i=b then 1 else 0) := by
    have e := laplace_linear w (fun j => H j b) (fun j => H j a) T⁻¹ (-T⁻¹) 0 i
    have val : u=fun j => T⁻¹*H j b + -T⁻¹*H j a+0 := by ext j; dsimp [u]; ring
    rw [val,e,lap,lap]; split_ifs <;> field_simp [tp.ne'] <;> ring
  have R := weak_pair_resistance w sym nn diag a b ab da db ε eps weak u cur
  simp only [u,hz,sub_zero,zero_sub,neg_div,sub_neg_eq_add,←add_div] at R
  have bound := (le_div_iff₀ tp).mp R
  calc
    _ = ((1/edgeDegree w a+1/edgeDegree w b)/(1+ε)*T)/2 := by field_simp
    _ ≤ _ := by linarith

end Cover

