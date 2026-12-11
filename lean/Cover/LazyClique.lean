/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Cover.CliqueMinimum
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic
/-! # Uniform holding masses attain the leading cover-time constant -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset Filter Real
open scoped Topology
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem clique_cost_dilation (a s u : V → ℝ) (t : ℝ) (nz : t≠0)
    (scale : ∀ i,degree a u i=t*degree a s i) : cliqueCost a u=t*cliqueCost a s := by
  have val (S : Finset V) (x : V) :
      rankWait a (fun i => degree a u i/a i) S x=t*rankWait a (fun i => degree a s i/a i) S x := by
    unfold rankWait; simp only [scale,mul_add,mul_sum,mul_ite,mul_zero]
    congr 1
    · split_ifs <;> ring
    · apply sum_congr rfl; intro i _; ring
  unfold cliqueCost
  simp only [val]
  simp only [scale]
  have e (x : V) : t*degree a s x*(t*rankWait a (fun i => degree a s i/a i) (univ.erase x) x)=
      (t*t)*(degree a s x*rankWait a (fun i => degree a s i/a i) (univ.erase x) x) := by ring
  simp only [e,←mul_sum,mul_div_mul_left _ _ nz]; field_simp [nz] <;> ring

theorem lazy_complete_exact (k : ℕ) (card : Fintype.card V=k+2) (p : ℝ) (hp : p<1) :
    let c := 1/((k:ℝ)+2)
    cliqueCost (fun _ : V => c) (fun _ => c*(1-c)*p/(1-p)) =
      ((k:ℝ)+1)*(harmonic (k+1):ℝ)/(1-p) := by
  let c := 1/((k:ℝ)+2)
  have scale (i : V) : degree (fun _ : V => c) (fun _ => c*(1-c)*p/(1-p)) i=
      (1-p)⁻¹*degree (fun _ => c) (fun _ => 0) i := by unfold degree; field_simp [(sub_pos.mpr hp).ne']; ring
  dsimp only
  rw [clique_cost_dilation _ _ _ _ (inv_ne_zero (sub_pos.mpr hp).ne') scale,clique_cover_uniform k card]
  ring


theorem complete_leading_constant :
    Tendsto (fun n : ℕ => n*(harmonic n:ℝ)/(((n:ℝ)+1)*log ((n:ℝ)+1))) atTop (𝓝 1) := by
  have nt : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have it := tendsto_inv_atTop_zero.comp nt
  have il := tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp nt)
  have e := tendsto_harmonic_sub_log_add_one.mul il
  have lim : Tendsto (fun n : ℕ => (1-((n:ℝ)+1)⁻¹)*(1+((harmonic n:ℝ)-log ((n:ℝ)+1))*(log ((n:ℝ)+1))⁻¹)) atTop (𝓝 1) := by
    have one : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa [Function.comp_def] using (one.sub it).mul (one.add e)
  apply lim.congr'; filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have nn : (0:ℝ)<n := by exact_mod_cast hn
  have pos : 0<log ((n:ℝ)+1) := log_pos (by linarith)
  field_simp [pos.ne']; ring

end Cover

