/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.Electrical
public import Cover.Independent
import Mathlib.Tactic
/-! # A two-vertex resistance test and weak-transition bound -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem laplace_energy (w : V → V → ℝ) (sym : ∀ i j,w i j=w j i) (u : V → ℝ) :
    2*(∑ i,u i*laplace w u i)=∑ i,∑ j,w i j*(u i-u j)^2 := by
  have rev : (∑ i,∑ j,w i j*u j^2)=∑ i,∑ j,w i j*u i^2 := by
    rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [sym j i]
  have expand (i j : V) : w i j*(u i-u j)^2 =
      2*(u i*(w i j*(u i-u j)))-w i j*u i^2+w i j*u j^2 := by ring
  simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,rev,laplace]; ring

/-- Thomson's test in voltage form. A trial potential supported on the
two endpoints already yields the weak-pair bound with the printed factor. -/
theorem weak_pair_resistance (w : V → V → ℝ) (sym : ∀ i j,w i j=w j i)
    (nn : ∀ i j,0≤w i j) (diag : ∀ i,w i i=0)
    (a b : V) (ab : a≠b) (da : 0<edgeDegree w a) (db : 0<edgeDegree w b)
    (ε : ℝ) (eps : 0≤ε)
    (weak : (w a b/edgeDegree w a)*(w b a/edgeDegree w b)≤ε^2)
    (u : V → ℝ) (current : ∀ i,laplace w u i=(if i=a then 1 else 0)-(if i=b then 1 else 0)) :
    (1/edgeDegree w a+1/edgeDegree w b)/(1+ε) ≤ u a-u b := by
  let A := edgeDegree w a
  let B := edgeDegree w b
  let t := (1+ε)⁻¹
  let x := t/A
  let y := t/B
  let v (i : V) := (if i=a then x else 0)-(if i=b then y else 0)
  have va : v a=x := by simp [v,ab]
  have vb : v b= -y := by simp [v,ab.symm]
  have lap (i : V) : laplace w v i=edgeDegree w i*v i-w i a*x+w i b*y := by
    unfold laplace; conv_lhs => simp only [mul_sub,sum_sub_distrib,←sum_mul]
    change edgeDegree w i*v i-_=_
    congr 1 <;> try ring
    simp [v,mul_sub,mul_ite,sum_sub_distrib]; ring
  have dot (z : V → ℝ) : (∑ i,v i*z i)=x*z a-y*z b := by simp [v,sub_mul,ite_mul,sum_sub_distrib]
  have eval : ∑ i,v i*laplace w v i = A*x^2+B*y^2+2*w a b*x*y := by
    rw [dot,lap,lap,va,vb,diag,diag,sym b a]; dsimp only [A,B]; ring
  have dotU (z : V → ℝ) : (∑ i,z i*laplace w u i)=z a-z b := by
    simp [current,mul_sub,mul_ite,sum_sub_distrib]
  let f (i : V) := u i-v i
  have en := laplace_energy w sym f
  have pos : 0≤∑ i,∑ j,w i j*(f i-f j)^2 := sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (nn i j) (sq_nonneg _)
  have subL (i : V) : laplace w f i=laplace w u i-laplace w v i := by
    unfold laplace; rw [←sum_sub_distrib]; apply sum_congr rfl; intro j _; dsimp [f]; ring
  have split (i : V) : f i*laplace w f i =
      u i*laplace w u i-u i*laplace w v i-v i*laplace w u i+v i*laplace w v i := by rw [subL]; dsimp [f]; ring
  simp only [split,sum_add_distrib,sum_sub_distrib,dirichlet_reciprocity w sym u v,dotU,eval,va,vb] at en
  have small : 2*w a b≤ε*(A+B) := by
    rw [sym b a] at weak
    change (w a b/A)*(w a b/B)≤_ at weak
    have pA : 0<A := da; have pB : 0<B := db
    field_simp at weak
    nlinarith only [sq_nonneg (ε*(A-B)),weak, mul_nonneg eps (add_pos pA pB).le, nn a b]
  have pA : 0<A := da; have pB : 0<B := db
  have Z : 0<1+ε := by linarith
  have e : (1/A+1/B)/(1+ε) ≤ 2*(x+y)-(A*x^2+B*y^2+2*w a b*x*y) := by
    dsimp [x,y,t]; field_simp; nlinarith only [small]
  change (1/A+1/B)/(1+ε) ≤ _
  linarith only [e,en,pos]

end Cover

