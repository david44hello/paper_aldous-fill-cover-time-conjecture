/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.Ohwa
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic
/-! # Exact Dirichlet solutions on a cycle of arbitrary resistors -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def cycleLap (σ : Equiv.Perm V) (r f : V → ℝ) (i : V) : ℝ :=
  (f i-f (σ i))/r i-(f (σ.symm i)-f i)/r (σ.symm i)

private theorem integrate_cycle (σ : Equiv.Perm V) (orbit : ∀ i j : V, ∃ n : ℕ,σ^[n] i=j)
    (b : V) (u : V → ℝ) (net : ∑ i,u i=0) :
    ∃ f : V → ℝ, f b=0 ∧ ∀ i,f i-f (σ i)=u i := by
  let A : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f i => f i-f (σ i)+f b
      map_add' := by intro f g; ext i; simp; ring
      map_smul' := by intro c f; ext i; simp; ring }
  letI : Nonempty V := ⟨b⟩
  have cp : (0:ℝ)<Fintype.card V := by exact_mod_cast Fintype.card_pos
  have pin (f : V → ℝ) (h : ∑ i,A f i=0) : f b=0 := by
    change (∑ i,(f i-f (σ i)+f b))=0 at h
    simp only [sum_add_distrib,sum_sub_distrib,Equiv.sum_comp σ,sub_self,zero_add,sum_const,card_univ,nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left cp.ne'
  have inj : Function.Injective A := by
    rw [←LinearMap.ker_eq_bot]; apply LinearMap.ker_eq_bot'.mpr
    intro f h; have hb := pin f (by simp [h])
    have step (i : V) : f (σ i)=f i := by have e := congrFun h i; change f i-f (σ i)+f b=0 at e; linarith
    ext i; obtain ⟨n,e⟩ := orbit b i
    have fixed (k : ℕ) : f (σ^[k] b)=f b := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',step,ih]
    simpa [e,hb] using fixed n
  obtain ⟨f,h⟩ := (LinearMap.injective_iff_surjective.mp inj) u
  have hb := pin f (by rw [h,net])
  exact ⟨f,hb,fun i => by have e := congrFun h i; change _- _+f b=u i at e; simpa [hb] using e⟩

theorem cycle_poisson (σ : Equiv.Perm V) (orbit : ∀ i j : V, ∃ n : ℕ,σ^[n] i=j)
    (r : V → ℝ) (pos : ∀ i,0<r i) (b : V) (load : V → ℝ) (net : ∑ i,load i=0) :
    ∃ f : V → ℝ, f b=0 ∧ ∀ i,cycleLap σ r f i=load i := by
  letI : Nonempty V := ⟨b⟩
  have rp : 0<∑ i,r i := sum_pos (fun i _ => pos i) univ_nonempty
  obtain ⟨j,_,hj⟩ := integrate_cycle σ orbit b (fun i => -load (σ i)) (by simp [Equiv.sum_comp σ,net])
  let c := (∑ i,r i*j i)/(∑ i,r i)
  have zero : ∑ i,r i*(j i-c)=0 := by simp only [mul_sub,sum_sub_distrib,←sum_mul,c,mul_div_cancel₀ _ rp.ne',sub_self]
  obtain ⟨f,hb,hf⟩ := integrate_cycle σ orbit b _ zero
  refine ⟨f,hb,fun i => ?_⟩
  have edge (i : V) : (f i-f (σ i))/r i=j i-c := by rw [hf,mul_div_cancel_left₀ _ (pos i).ne']
  have e := edge (σ.symm i); simp only [Equiv.apply_symm_apply] at e
  have z := hj (σ.symm i); simp only [Equiv.apply_symm_apply] at z
  unfold cycleLap; rw [edge,e]; linarith

def parallelR (r : V → ℝ) (e : V) : ℝ :=
  r e*((∑ i,r i)-r e)/(∑ i,r i)

/-- The grounded voltage at the source of unit edge current equals the
parallel resistance of the edge and the series path around the cycle. -/
theorem cycle_voltage (σ : Equiv.Perm V) (orbit : ∀ i j : V, ∃ n : ℕ,σ^[n] i=j)
    (r : V → ℝ) (pos : ∀ i,0<r i) (e : V) :
    ∃ f : V → ℝ, f (σ e)=0 ∧ f e=parallelR r e ∧
      ∀ i,cycleLap σ r f i=(if i=e then 1 else 0)-(if i=σ e then 1 else 0) := by
  let R := ∑ i,r i
  letI : Nonempty V := ⟨e⟩
  have rp : 0<R := sum_pos (fun i _ => pos i) univ_nonempty
  let j (i : V) : ℝ := (if i=e then 1 else 0)-r e/R
  have net : ∑ i,r i*j i=0 := by simp [j,mul_sub,mul_ite,sum_sub_distrib,←sum_mul,R,mul_div_cancel₀ _ (show (∑ i,r i)≠0 from rp.ne')]
  obtain ⟨f,base,hf⟩ := integrate_cycle σ orbit (σ e) _ net
  refine ⟨f,base,?_,?_⟩
  · have z := hf e; rw [base,sub_zero] at z
    rw [z]; simp only [j,ite_true,parallelR]; change _=r e*(R-r e)/R; field_simp [rp.ne']
  · intro i; have h := hf (σ.symm i); simp only [Equiv.apply_symm_apply] at h
    simp only [cycleLap,h,hf,mul_div_cancel_left₀ _ (pos _).ne',j,Equiv.symm_apply_eq]
    ring

theorem cycle_reciprocity (σ : Equiv.Perm V) (r f g : V → ℝ) :
    ∑ i,f i*cycleLap σ r g i = ∑ i,g i*cycleLap σ r f i := by
  have energy (f g : V → ℝ) : (∑ i,f i*cycleLap σ r g i)=
      ∑ i,(f i-f (σ i))*(g i-g (σ i))/r i := by
    unfold cycleLap; simp only [mul_sub,sum_sub_distrib]
    rw [←Equiv.sum_comp σ (fun i => f i*((g (σ.symm i)-g i)/r (σ.symm i)))]
    simp only [Equiv.symm_apply_apply,←sum_sub_distrib]
    apply sum_congr rfl; intro i _; ring
  rw [energy,energy]; apply sum_congr rfl; intro i _; ring

theorem cycle_lap_linear (σ : Equiv.Perm V) (r f g : V → ℝ) (c d b : ℝ) (x : V) :
    cycleLap σ r (fun i => c*f i+d*g i+b) x=c*cycleLap σ r f x+d*cycleLap σ r g x := by
  unfold cycleLap; ring

/-- Construct all one- and two-vertex hitting costs from the cycle
Poisson equations. Their stationary alternating sum is exactly the
electrical formula, and the grounded functions vanish at their targets. -/
theorem cycle_hitting_data (σ : Equiv.Perm V) (orbit : ∀ i j : V, ∃ n : ℕ,σ^[n] i=j)
    (r d : V → ℝ) (hr : ∀ i,0<r i) (hd : ∀ i,0<d i) (size : 3≤Fintype.card V) :
    ∃ H J : V → V → ℝ,
      (∀ a,H a a=0) ∧ (∀ a x,x≠a → cycleLap σ r (fun i => H i a) x=d x) ∧
      (∀ a,J a a=0 ∧ J (σ a) a=0) ∧
      (∀ a x,x≠a → x≠σ a → cycleLap σ r (fun i => J i a) x=d x) ∧
      (∑ i,d i)/(2*∑ i,1/r i)*((Fintype.card V:ℝ)*(Fintype.card V-1)/2) ≤
        ∑ x,(d x/(∑ i,d i))*((∑ i,H x i)-∑ e,J x e) := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let T := ∑ i,d i
  let π := fun i => d i/T
  have tp : 0<T := sum_pos (fun i _ => hd _) univ_nonempty
  have mass : ∑ i,π i=1 := by dsimp [π]; rw [←sum_div]; exact div_self tp.ne'
  have one (a : V) := cycle_poisson σ orbit r hr a (fun i => d i-(if i=a then T else 0))
    (by simp [sum_sub_distrib,T])
  choose h hz he using one
  have both (a : V) := cycle_voltage σ orbit r hr a
  choose u ub ua ue using both
  let R := parallelR r
  have rp (e : V) : 0<R e := by
    have total := sum_pos (fun i _ => hr i) univ_nonempty
    have other := sum_pos (s := univ.erase e) (fun i _ => hr i) (card_pos.mp (by simp [card_erase_of_mem]; omega))
    have split := univ.sum_erase_add r (mem_univ e)
    exact div_pos (mul_pos (hr e) (by linarith)) total
  let v (x e : V) := u e x/R e
  have ends (e : V) : v e e=1 ∧ v (σ e) e=0 := by simp [v,ub,ua,R,(rp e).ne',show parallelR r e≠0 from (rp e).ne']
  have hit (a b : V) (z : V → ℝ) (base : z b=0)
      (eq : ∀ i,cycleLap σ r z i=(if i=a then 1 else 0)-(if i=b then 1 else 0)) :
      h b a=∑ i,z i*d i := by
    have reci := cycle_reciprocity σ r z (h b)
    simp only [he,eq,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero] at reci
    simpa [base,hz] using reci.symm
  have fwd (e : V) : h (σ e) e=T*R e*∑ x,π x*v x e := by
    rw [hit e (σ e) (u e) (ub e) (ue e),mul_sum]; apply sum_congr rfl; intro x _
    dsimp only [π,v]; field_simp [tp.ne',(rp e).ne']
  have rev (e : V) : h e (σ e)=T*R e*(1-∑ x,π x*v x e) := by
    let z (x : V) := R e-u e x
    have hz' : z e=0 := sub_eq_zero.mpr (ua e).symm
    have eq (i : V) : cycleLap σ r z i=(if i=σ e then 1 else 0)-(if i=e then 1 else 0) := by
      have h := ue e i; unfold cycleLap at *; dsimp [z]; linear_combination -h
    rw [hit (σ e) e z hz' eq,←mass,mul_sub,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl; intro x _
    dsimp only [π,v,z]; field_simp [tp.ne',(rp e).ne']
  let J (x e : V) := (h e x+h (σ e) x-v x e*h (σ e) e-(1-v x e)*h e (σ e))/2
  refine ⟨fun x e => h e x,J,hz,fun a x ne => by simpa [ne] using he a x,?_,?_,?_⟩
  · intro e; simp [J,hz,(ends e).1,(ends e).2]
  · intro e x xa xb
    have a := he e x; have b := he (σ e) x; have c := ue e x
    simp only [xa,xb,ite_false,sub_zero,sub_self] at a b c
    unfold cycleLap at a b c ⊢
    dsimp only [J,v]
    linear_combination (norm := ring_nf) (a+b)/2 + ((h e (σ e)-h (σ e) e)/(2*R e))*c
  · have exactId := cycle_stationary_identity σ π mass (fun x e => h e x) J v R T
      (fun x e => by dsimp [J]; ring) fwd rev
    rw [exactId]
    exact cycle_resistance_bound r (fun e => ∑ x,π x*v x e) hr size T tp

end Cover
