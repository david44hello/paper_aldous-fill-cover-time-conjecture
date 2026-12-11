/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
/-! # Green reciprocity, commute times and single-vertex elimination -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def laplace (w : V → V → ℝ) (f : V → ℝ) (i : V) : ℝ :=
  ∑ j,w i j*(f i-f j)

theorem dirichlet_reciprocity (w : V → V → ℝ) (symm : ∀ i j,w i j=w j i) (f g : V → ℝ) :
    (∑ i,f i*laplace w g i) = ∑ i,g i*laplace w f i := by
  unfold laplace; simp only [mul_sum,mul_sub,sum_sub_distrib]
  have diag : (∑ i,∑ j,f i*(w i j*g i))=∑ i,∑ j,g i*(w i j*f i) := by
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  rw [diag]; congr 1; rw [sum_comm]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [symm j i]; ring

/-- Testing the two Dirichlet equations against each other gives the
oriented hitting time directly, including all holding mass in d. -/
theorem hitting_reciprocity (w : V → V → ℝ) (symm : ∀ i j,w i j=w j i)
    (a b : V) (v h d : V → ℝ) (R : ℝ) (hr : R≠0)
    (boundary : h b=0) (ground : v b=0)
    (current : ∀ i,laplace w v i=((if i=a then 1 else 0)-(if i=b then 1 else 0))/R)
    (poisson : ∀ i,laplace w h i=d i-(if i=b then ∑ j,d j else 0)) :
    h a=R*∑ i,v i*d i := by
  have e := dirichlet_reciprocity w symm v h
  simp only [current,poisson,←mul_div_assoc,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,←sum_div] at e
  simp [ground,boundary] at e
  field_simp [hr] at e; linarith

def edgeDegree (w : V → V → ℝ) (v : V) : ℝ := ∑ i,w v i

/-- Trace of the Schur complement after eliminating v, in conductance coordinates. -/
def kronTrace (w : V → V → ℝ) (v : V) : ℝ :=
  ∑ i∈univ.erase v, (edgeDegree w i - (w v i)^2/edgeDegree w v)

theorem kron_trace_loss (w : V → V → ℝ) (diag : ∀ i,w i i=0) (v : V) :
    kronTrace w v=(∑ i,edgeDegree w i)-edgeDegree w v-(∑ i,w v i^2)/edgeDegree w v := by
  unfold kronTrace; rw [sum_sub_distrib,←sum_div]
  rw [←univ.sum_erase_add (edgeDegree w) (mem_univ v),←univ.sum_erase_add (fun i => w v i^2) (mem_univ v)]
  simp [diag]

theorem weighted_kron_trace (w : V → V → ℝ) (diag : ∀ i,w i i=0)
    (pos : ∀ i,0<edgeDegree w i) (k : ℕ) (size : Fintype.card V=k+2) :
    ∑ v,edgeDegree w v*kronTrace w v ≤
      (k:ℝ)/(k+1)*(∑ i,edgeDegree w i)^2 := by
  let T := ∑ v,edgeDegree w v
  have card : (Fintype.card V:ℝ)=(k:ℝ)+2 := by exact_mod_cast size
  have row (v : V) : (edgeDegree w v)^2 ≤ ((k:ℝ)+1)*(∑ i,w v i^2) := by
    have cs := sum_mul_sq_le_sq_mul_sq (univ.erase v) (fun _ : V => (1:ℝ)) (w v)
    simp only [one_mul,one_pow,sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,mul_one,size,
      Nat.add_sub_cancel_right,Nat.cast_succ] at cs
    have e := univ.sum_erase_add (w v) (mem_univ v)
    have sq := univ.sum_erase_add (fun i => w v i^2) (mem_univ v)
    simp only [diag,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero] at e sq
    rw [e,sq] at cs
    rw [show k+2-1=k+1 by omega,Nat.cast_add,Nat.cast_one] at cs
    exact cs
  have allRows := sum_le_sum (s := univ) fun v _ => row v
  rw [←mul_sum] at allRows
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1:ℝ)) (edgeDegree w)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,card] at cs
  have e (v : V) : edgeDegree w v*kronTrace w v =
      edgeDegree w v*T-(edgeDegree w v)^2-∑ i,w v i^2 := by
    rw [kron_trace_loss w diag]; change _*(T-_-_)=_; field_simp [(pos v).ne']
  simp_rw [e,sum_sub_distrib,←sum_mul]
  change T*T-_-_≤_*(T^2)
  have z : (0:ℝ)<k+1 := by positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ z]
  change T^2≤_ at cs
  nlinarith only [cs,allRows]

end Cover

