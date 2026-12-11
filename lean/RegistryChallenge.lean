/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section
noncomputable section

namespace Cover
open Finset Real
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def cliqueGap (a : V → ℝ) : ℝ :=
  let n := (Fintype.card V : ℝ)
  let q := ∑ i, a i^2
  (n-1)*(q-∑ i,a i^3)+(1-q)^2/(n-1)-(1-q)
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [DecidableEq V]

def waitAux (a : V → ℝ) : ℕ → Finset V → ℝ
  | 0, _ => 0
  | n+1, S => (1+∑ i∈S,a i*waitAux a n (S.erase i))/(∑ i∈S,a i)

def coupon (a : V → ℝ) (S : Finset V) : ℝ := waitAux a S.card S
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def rankWait (a b : V → ℝ) (S : Finset V) (x : V) : ℝ :=
  (if S.Nonempty then b x else 0)+∑ i,a i*b i*coupon a (S.erase i)
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def degree (a s : V → ℝ) (i : V) : ℝ := a i*(1-a i)+s i

def cliqueCost (a s : V → ℝ) : ℝ :=
  (∑ x, degree a s x * rankWait a (fun i => degree a s i/a i) (univ.erase x) x) /
    ∑ x, degree a s x
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def laplace (w : V → V → ℝ) (f : V → ℝ) (i : V) : ℝ :=
  ∑ j,w i j*(f i-f j)

def edgeDegree (w : V → V → ℝ) (v : V) : ℝ := ∑ i,w v i

def kronTrace (w : V → V → ℝ) (v : V) : ℝ :=
  ∑ i∈univ.erase v, (edgeDegree w i - (w v i)^2/edgeDegree w v)

theorem weighted_kron_trace (w : V → V → ℝ) (diag : ∀ i,w i i=0)
    (pos : ∀ i,0<edgeDegree w i) (k : ℕ) (size : Fintype.card V=k+2) :
    ∑ v,edgeDegree w v*kronTrace w v ≤
      (k:ℝ)/(k+1)*(∑ i,edgeDegree w i)^2 := by
  sorry
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

open Matrix
open scoped MatrixOrder

theorem cover_green_posdef (G L P : Matrix V V ℝ) (sym : G.IsHermitian)
    (hL : L.PosSemidef) (ker : ∀ x : V → ℝ,L *ᵥ x=0 → ∃ c : ℝ,x=fun _ => c)
    (dynkin : L*G=1-Pᵀ) (nn : ∀ i j,0≤P i j) (rows : ∀ i,∑ j,P i j=1)
    (unique : ∀ y : V → ℝ,(∑ i,y i)=0 → Pᵀ *ᵥ y=y → y=0)
    (μ : V → ℝ) (mass : ∑ i,μ i=1) (g : ℝ) (gp : 0<g)
    (equil : G *ᵥ μ=fun _ => g) : G.PosDef := by
  sorry

theorem green_variational (G : Matrix V V ℝ) (pd : G.PosDef) (μ ν : V → ℝ)
    (mass : ∑ i,μ i=1) (mass' : ∑ i,ν i=1) (g : ℝ) (equil : G *ᵥ μ=fun _ => g) :
    ν ⬝ᵥ (G *ᵥ ν) = g+(ν-μ) ⬝ᵥ (G *ᵥ (ν-μ)) ∧
      g≤ν ⬝ᵥ (G *ᵥ ν) ∧ (ν ⬝ᵥ (G *ᵥ ν)=g ↔ ν=μ) := by
  sorry
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

open Matrix

def coverBlock (G Q : Matrix V V ℝ) (p : V → ℝ) (r : ℝ) :
    Matrix (Option V) (Option V) ℝ
  | some i,some j => G i j + Q i j
  | some i,none => (G *ᵥ p) i
  | none,some j => (p ᵥ* G) j
  | none,none => r+p ⬝ᵥ (G *ᵥ p)

theorem cover_kron_monotone (G Q : Matrix V V ℝ) (p : V → ℝ) (r g : ℝ)
    (pp : ∀ i,0≤p i) (mass : ∑ i,p i=1) (nn : ∀ i j,0≤Q i j)
    (minimum : ∀ z : V → ℝ,(∀ i,0≤z i) → (∑ i,z i)=1 → g≤z ⬝ᵥ (G *ᵥ z))
    (ν : Option V → ℝ) (non : ∀ i,0≤ν i) (prob : ∑ i,ν i=1) :
    g+(ν none)^2*r ≤ ν ⬝ᵥ (coverBlock G Q p r *ᵥ ν) := by
  sorry

theorem cover_leaf_gain (G Q : Matrix V V ℝ) (p q : V → ℝ) (r g : ℝ)
    (pp : ∀ i,0≤p i) (mass : ∑ i,p i=1)
    (dom : ∀ i j,q i*r≤Q i j)
    (minimum : ∀ z : V → ℝ,(∀ i,0≤z i) → (∑ i,z i)=1 → g≤z ⬝ᵥ (G *ᵥ z))
    (ν : Option V → ℝ) (non : ∀ i,0≤ν i) (prob : ∑ i,ν i=1)
    (stationary : ∑ i,ν (some i)*q i=ν none) :
    g+ν none*r ≤ ν ⬝ᵥ (coverBlock G Q p r *ᵥ ν) := by
  sorry
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def leafCoeff (m : ℕ) : ℝ := ((harmonic m:ℝ)-1/2)/m

theorem leaf_peeling (ρ μ : V → ℝ) (k : ℕ) (hk : 2≤k) (card : Fintype.card V=k+1)
    (rpos : ∀ i,0<ρ i) (mass : ∑ i,μ i=1) (R g : ℝ) (paths : ∑ i,ρ i≤R)
    (peel : ∀ i,leafCoeff k*(R-ρ i)+μ i*ρ i ≤ g) :
    leafCoeff (k+1)*R ≤ g := by
  sorry

theorem kron_harmonic_step (w : V → V → ℝ) (diag : ∀ i,w i i=0)
    (pos : ∀ i,0<edgeDegree w i) (k : ℕ) (kp : 0<k) (size : Fintype.card V=k+2)
    (g : ℝ) (child : V → ℝ) (tracePos : ∀ v,0<kronTrace w v)
    (inductionBound : ∀ v,(k:ℝ)*(harmonic k:ℝ)≤kronTrace w v*child v)
    (gap : 1≤∑ v,edgeDegree w v*(g-child v)) :
    ((k:ℝ)+1)*(harmonic (k+1):ℝ) ≤ (∑ v,edgeDegree w v)*g := by
  sorry
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

open Real Filter
open scoped Topology

def feigeProfile (n p : ℝ) : ℝ :=
  n/(1-p)*((log n-1)/(log n+1))*(log n-log (log n*(log n+1))-423/1000)
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

inductive CycleState (σ : Equiv.Perm V) : V → Finset V → Prop
  | start (x : V) : CycleState σ x (univ.erase x)
  | step {x y : V} {S : Finset V} : CycleState σ x S →
      (σ x=y ∨ σ y=x ∨ y=x) → CycleState σ y (S.erase y)
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def cycleSystem (σ : Equiv.Perm V) (r d : V → ℝ) (F : Finset V → V → ℝ) : Prop :=
  (∀ x,F ∅ x=0) ∧ ∀ S : Finset V, S.Nonempty → ∀ x,CycleState σ x S →
    (F S x-F (S.erase (σ x)) (σ x))/r x+
    (F S x-F (S.erase (σ.symm x)) (σ.symm x))/r (σ.symm x)=d x

theorem cycle_cover_minimum (σ : Equiv.Perm V) (orbit : ∀ i j : V, ∃ n : ℕ,σ^[n] i=j)
    (r d : V → ℝ) (hr : ∀ i,0<r i) (hd : ∀ i,0<d i) (size : 3≤Fintype.card V) :
    (∃ F,cycleSystem σ r d F) ∧ ∀ F,cycleSystem σ r d F →
      (∑ i,d i)/(2*∑ i,1/r i)*((Fintype.card V:ℝ)*(Fintype.card V-1)/2) ≤
        ∑ x,(d x/(∑ i,d i))*F (univ.erase x) x := by
  sorry
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def connectedWeights (w : V → V → ℝ) : Prop :=
  ∀ S : Finset V,S.Nonempty → S≠univ → ∃ i∈S,∃ j∉S,0<w i j

def coverSystem (w : V → V → ℝ) (d : V → ℝ) (F : Finset V → V → ℝ) : Prop :=
  (∀ i,F ∅ i=0) ∧ ∀ S : Finset V,S.Nonempty →
    (∀ i∈S,F S i=F (S.erase i) i) ∧ ∀ i∉S,laplace w (F S) i=d i
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

open Real

theorem weighted_feige (w : V → V → ℝ) (s : V → ℝ) (nn : ∀ i j,0≤w i j)
    (sym : ∀ i j,w i j=w j i) (diag : ∀ i,w i i=0) (conn : connectedWeights w)
    (loops : ∀ i,0≤s i) (size : 16≤Fintype.card V) :
    let d := fun i => edgeDegree w i+s i
    let T := ∑ i,d i
    let p := (∑ i,s i)/T
    (∃ F,coverSystem w d F) ∧ ∀ F,coverSystem w d F →
      feigeProfile (Fintype.card V:ℝ) p < ∑ x,(d x/T)*F univ x := by
  sorry

theorem weighted_feige_uniform (η : ℝ) (ηp : 0<η) :
    ∃ N : ℕ,∀ n : ℕ,N≤n → ∀ (w : Fin n → Fin n → ℝ) (s : Fin n → ℝ),
      (∀ i j,0≤w i j) → (∀ i j,w i j=w j i) → (∀ i,w i i=0) →
      connectedWeights w → (∀ i,0≤s i) →
      let d := fun i => edgeDegree w i+s i
      let T := ∑ i,d i
      let p := (∑ i,s i)/T
      ∀ F,coverSystem w d F →
        (1-η)*(n:ℝ)*Real.log n/(1-p) < ∑ x,(d x/T)*F univ x := by
  sorry
end Cover

namespace Cover
open Finset Filter Real
open scoped Topology
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem lazy_complete_exact (k : ℕ) (card : Fintype.card V=k+2) (p : ℝ) (hp : p<1) :
    let c := 1/((k:ℝ)+2)
    cliqueCost (fun _ : V => c) (fun _ => c*(1-c)*p/(1-p)) =
      ((k:ℝ)+1)*(harmonic (k+1):ℝ)/(1-p) := by
  sorry

theorem complete_leading_constant :
    Tendsto (fun n : ℕ => n*(harmonic n:ℝ)/(((n:ℝ)+1)*log ((n:ℝ)+1))) atTop (𝓝 1) := by
  sorry
end Cover

namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem clique_cover_lower (a s : V → ℝ) (ha : ∀ i,0<a i) (hs : ∀ i,0≤s i)
    (total : ∑ i,a i=1) (k : ℕ) (hk : 0<k) (card : Fintype.card V=k+2) :
    let H := (harmonic k:ℝ)
    (H*cliqueGap a + ∑ i,s i*(1+((k:ℝ)-1+2*a i)*H))/(∑ i,degree a s i) ≤
      cliqueCost a s - ((k:ℝ)+1)*(harmonic (k+1):ℝ) := by
  sorry

theorem clique_cover_minimum (a s : V → ℝ) (ha : ∀ i,0<a i) (hs : ∀ i,0≤s i)
    (total : ∑ i,a i=1) (k : ℕ) (hk : 0<k) (card : Fintype.card V=k+2) :
    ((k:ℝ)+1)*(harmonic (k+1):ℝ) ≤ cliqueCost a s ∧
    (cliqueCost a s=((k:ℝ)+1)*(harmonic (k+1):ℝ) ↔
      (∀ i,a i=1/(Fintype.card V:ℝ)) ∧ ∀ i,s i=0) := by
  sorry
end Cover
