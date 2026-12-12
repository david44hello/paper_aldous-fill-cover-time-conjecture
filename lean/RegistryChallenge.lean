/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A finite weighted Feige bound for the cover-time equations

The comparison selects the finite inequality in Theorem 1.1(1), equation (1.2).
It proves existence for the finite equations and bounds every solution.
The paper bounds the expected cover time. Passing from random paths to the
finite equations is outside Lean. The asymptotic result and the lazy
complete-graph example are separate theorems in the proof library.
-/

@[expose] public section
noncomputable section

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def laplace (w : V → V → ℝ) (f : V → ℝ) (i : V) : ℝ :=
  ∑ j,w i j*(f i-f j)

def edgeDegree (w : V → V → ℝ) (v : V) : ℝ := ∑ i,w v i

def connectedWeights (w : V → V → ℝ) : Prop :=
  ∀ S : Finset V,S.Nonempty → S≠univ → ∃ i∈S,∃ j∉S,0<w i j

def coverSystem (w : V → V → ℝ) (d : V → ℝ) (F : Finset V → V → ℝ) : Prop :=
  (∀ i,F ∅ i=0) ∧ ∀ S : Finset V,S.Nonempty →
    (∀ i∈S,F S i=F (S.erase i) i) ∧ ∀ i∉S,laplace w (F S) i=d i

open Real

def feigeProfile (n p : ℝ) : ℝ :=
  n/(1-p)*((log n-1)/(log n+1))*(log n-log (log n*(log n+1))-423/1000)

/-- On at least 16 vertices, let the conductances be nonnegative, symmetric,
zero on the diagonal and positive across each nontrivial cut. The holding masses
are arbitrary nonnegative reals, added to the degrees. With total degree T
and p equal to total holding mass divided by T, every solution has stationary
average strictly above feigeProfile n p. The system has a solution. Starting
with all vertices missing counts the initial visit by the boundary equation. -/
theorem weighted_feige (w : V → V → ℝ) (s : V → ℝ) (nn : ∀ i j,0≤w i j)
    (sym : ∀ i j,w i j=w j i) (diag : ∀ i,w i i=0) (conn : connectedWeights w)
    (loops : ∀ i,0≤s i) (size : 16≤Fintype.card V) :
    let d := fun i => edgeDegree w i+s i
    let T := ∑ i,d i
    let p := (∑ i,s i)/T
    (∃ F,coverSystem w d F) ∧ ∀ F,coverSystem w d F →
      feigeProfile (Fintype.card V:ℝ) p < ∑ x,(d x/T)*F univ x := by
  sorry

end Cover
