/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
-/
module
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
/-! # The harmonic constant and the sharp weighted Feige profile -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Cover
open Finset
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

open Real Filter
open scoped Topology

private def lowerBlock (N : ℕ) : ℕ → ℕ → ℕ
  | 0, a => N/(a+1)
  | b+1, a => lowerBlock N b a + lowerBlock N b (a+2^b)

private theorem block_lower (N b a : ℕ) :
    (lowerBlock N b a:ℝ) ≤ N*(∑ i∈range (2^b),1/((a+i:ℕ)+1:ℝ)) := by
  induction b generalizing a with
  | zero =>
    simp only [lowerBlock,pow_zero,sum_range_one,Nat.add_zero,mul_one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self N (a+1)
  | succ b ih =>
    rw [lowerBlock,Nat.cast_add,pow_succ,mul_two,sum_range_add,mul_add]
    exact add_le_add (ih a) (by simpa [Nat.add_assoc] using ih (a+2^b))

/-- The decimal 0.423 in the finite bound requires gamma > 0.577.
The dyadic lower sum here uses integer division and kernel reduction. -/
theorem euler_gamma_577 : (577/1000:ℝ)<eulerMascheroniConstant := by
  have e := block_lower 1000000000 12 0
  have calcBlock : lowerBlock 1000000000 12 0 = 8895101925 := by decide +kernel
  rw [calcBlock] at e
  have sumEq : (∑ i∈range 4096,1/((0+i:ℕ)+1:ℝ))=(harmonic 4096:ℝ) := by
    unfold harmonic; push_cast; simp [one_div]
  change (8895101925:ℝ) ≤ (1000000000:ℝ)*(∑ i∈range 4096,1/((0+i:ℕ)+1:ℝ)) at e
  rw [sumEq] at e
  have hrec (j : ℕ) : (harmonic (j+1):ℝ)=(harmonic j:ℝ)+1/(j+1:ℝ) := by
    rw [harmonic_succ]; push_cast; rw [one_div]
  have hj := hrec 4095
  norm_num1 at hj
  have bound := eulerMascheroniSeq_lt_eulerMascheroniConstant 4095
  unfold eulerMascheroniSeq at bound
  have log4096 : log ((4095:ℝ)+1)=12*log 2 := by rw [show (4095:ℝ)+1=2^12 by norm_num,log_pow]; norm_num
  norm_num1 at log4096 bound
  rw [log4096] at bound
  linarith only [e,hj,bound,log_two_lt_d9]

theorem harmonic_log_margin (q : ℕ) (hq : q≠0) :
    log (q:ℝ)-423/1000 < (harmonic q:ℝ)-1 := by
  have e := eulerMascheroniConstant_lt_eulerMascheroniSeq' q
  simp only [eulerMascheroniSeq',hq,ite_false] at e
  linarith only [e,euler_gamma_577]

def feigeProfile (n p : ℝ) : ℝ :=
  n/(1-p)*((log n-1)/(log n+1))*(log n-log (log n*(log n+1))-423/1000)

/-- Final order-statistic step of Theorem 1.1(1), keeping the selected
subset size and its harmonic bound explicit. -/
theorem feige_from_subset (n p C : ℝ) (hn : 1<log n) (np : 0<n) (hp : p<1)
    (q : ℕ) (hq : 0<q) (large : n/(log n*(log n+1))≤q)
    (lower : n/(1-p)*((log n-1)/(log n+1))*((harmonic q:ℝ)-1)≤C) :
    feigeProfile n p<C := by
  apply lt_of_lt_of_le _ lower; apply mul_lt_mul_of_pos_left _ (by positivity [sub_pos.mpr hn,sub_pos.mpr hp])
  have lp : 0<log n := by linarith
  have e := Real.log_le_log (div_pos np (mul_pos lp (by linarith))) large
  rw [log_div np.ne' (by positivity)] at e
  linarith only [e,harmonic_log_margin q hq.ne']

/-- Uniformity in the loop mass is exact: the normalized expression
is a function of n alone for every p(n)<1. -/
theorem feige_leading_constant (p : ℝ → ℝ) (hp : ∀ n,p n<1) :
    Tendsto (fun n => (1-p n)*feigeProfile n (p n)/(n*log n)) atTop (𝓝 1) := by
  have inv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have small : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have logpart : Tendsto (fun x : ℝ => log (1+x⁻¹)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp (show Tendsto (fun x : ℝ => 1+x⁻¹) atTop (𝓝 1) by simpa using tendsto_const_nhds.add inv)
  have h : Tendsto (fun x : ℝ => ((1-x⁻¹)/(1+x⁻¹))*(1-(2*(log x/x)+(log (1+x⁻¹)+423/1000)*x⁻¹))) atTop (𝓝 1) := by
    convert ((tendsto_const_nhds.sub inv).div (tendsto_const_nhds.add inv) (by norm_num : (1:ℝ)+0≠0)).mul
      (tendsto_const_nhds.sub ((tendsto_const_nhds.mul small).add ((logpart.add tendsto_const_nhds).mul inv))) using 1 <;> norm_num
  apply (h.comp tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with n hn
  have ln := log_pos hn
  have np : 0<n := by linarith
  have fac : log n+1=log n*(1+(log n)⁻¹) := by field_simp
  unfold feigeProfile
  simp only [Function.comp_apply]
  rw [log_mul ln.ne' (by positivity),show log (log n+1)=log (log n)+log (1+(log n)⁻¹) by rw [fac,log_mul ln.ne' (by positivity)]]
  field_simp [(sub_pos.mpr (hp n)).ne',ln.ne',np.ne']; ring

end Cover

