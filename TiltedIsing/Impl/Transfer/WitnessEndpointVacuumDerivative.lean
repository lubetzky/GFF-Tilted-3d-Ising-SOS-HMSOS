-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Differentiation of the full scalar source-only increment -/

public section

open Filter
open scoped Classical Topology

namespace TiltedIsing.Impl.Transfer

open RG

private theorem witnessEndpoint_vacuumContraction_scale {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {r : ℕ} (d : SourceRGVacuumColorDatum r)
    (V Q : SourceRGRawKernel) (S : Finset (Fin r)) (t : ℂ) :
    sourceRGVacuumContraction g r d (fun i => if i ∈ S then (fun n a x => t * Q n a x) else V) =
      t ^ S.card * sourceRGVacuumContraction g r d (fun i => if i ∈ S then Q else V) := by
  let F := sourceRGRawMaskedInput d.family d.mask (fun i => if i ∈ S then Q else V)
  let F' := sourceRGRawMaskedInput d.family d.mask
    (fun i => if i ∈ S then (fun n a x => t * Q n a x) else V)
  have hF (i : Fin r) a x : F' i a x = (if i ∈ S then t else 1) * F i a x := by
    by_cases h : i ∈ S <;> by_cases hm : d.mask i a <;>
      simp [F', F, sourceRGRawMaskedInput, h, hm]
  have hprod (y : Fin _ → JetLeg × (ℤ × ℤ)) :
      jetKernelOneStepInputProduct d.family F' y =
        t ^ S.card * jetKernelOneStepInputProduct d.family F y := by
    unfold jetKernelOneStepInputProduct
    simp only [hF, Finset.prod_mul_distrib]
    rw [← Finset.prod_filter, show Finset.univ.filter (· ∈ S) = S by ext i; simp,
      Finset.prod_const]
  have hcontract α x :
      jetKernelOneStepContraction d.family g.value F' α x =
        t ^ S.card * jetKernelOneStepContraction d.family g.value F α x := by
    unfold jetKernelOneStepContraction
    simp only [hprod, mul_assoc, tsum_mul_left]
  unfold sourceRGVacuumContraction jetKernelOneStepAlternatingContraction
    jetKernelOneStepAlternating jetKernelOneStepNormalizedContraction
  dsimp only [F', F] at hcontract
  simp only [hcontract]
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  ring

private theorem witnessEndpoint_slotPowers_hasDerivAt {I : Type*}
    (m : I → ℕ) (c : I → ℂ) (hm : ∀ i, 0 < m i) (hs : Summable (fun i => ‖c i‖)) :
    HasDerivAt (fun t : ℂ => ∑' i, t ^ m i * c i)
      (∑' i, if m i = 1 then c i else 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hpoint (i : I) :
      Tendsto (fun t : ℂ => t ^ (m i - 1) * c i) (𝓝[≠] 0)
        (𝓝 (if m i = 1 then c i else 0)) := by
    have hc : Continuous (fun t : ℂ => t ^ (m i - 1) * c i) :=
      (continuous_id.pow _).mul continuous_const
    have h : Tendsto (fun t : ℂ => t ^ (m i - 1) * c i) (𝓝[≠] 0)
        (𝓝 ((0 : ℂ) ^ (m i - 1) * c i)) :=
      hc.continuousAt.continuousWithinAt
    by_cases hi : m i = 1
    · simp [hi]
    · have hpos : m i - 1 ≠ 0 := by have := hm i; omega
      simpa only [if_neg hi, zero_pow hpos, zero_mul] using h
  have hunit : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  have hbound : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ i, ‖t ^ (m i - 1) * c i‖ ≤ ‖c i‖ := by
    filter_upwards [hunit.filter_mono nhdsWithin_le_nhds] with t ht i
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht.le)
  apply (tendsto_tsum_of_dominated_convergence hs hpoint hbound).congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)] with t ht
  have ht' : t ≠ 0 := ht
  have hz : (∑' i, (0 : ℂ) ^ m i * c i) = 0 := by
    simp [fun i => (hm i).ne']
  rw [zero_add, hz, sub_zero, smul_eq_mul, ← tsum_mul_left]
  apply tsum_congr
  intro i
  conv_rhs =>
    rw [show m i = (m i - 1) + 1 by have := hm i; omega, pow_succ']
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht', one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the full source-only increment at an affine endpoint
is the absolutely convergent sum of singleton assignments. The majorant
is over the coefficients on the original orders, field-free data and
nonempty slot sets. The increment is the actual one from the prescribed
history, including its factorial and subtraction at zero (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sourceOnlyIncrement_hasDerivAt_of_absoluteMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (V Q : SourceRGRawKernel) :
    let I := Σ r : ℕ, SourceRGVacuumColorDatum (r + 1) ×
      {S : Finset (Fin (r + 1)) // S.Nonempty}
    let c (i : I) := ((i.1 + 1).factorial : ℂ)⁻¹ *
      sourceRGVacuumContraction g (i.1 + 1) i.2.1 (fun j => if j ∈ i.2.2.val then Q else V)
    Summable (fun i => ‖c i‖) →
    HasDerivAt (fun t : ℂ => sourceRGSourceOnlyIncrement g V (fun n a x => t * Q n a x))
      (∑' i : I, if i.2.2.val.card = 1 then c i else 0) 0 := by
  intro I c hs
  let m (i : I) := i.2.2.val.card
  have hm (i : I) : 0 < m i := Finset.card_pos.mpr i.2.2.property
  apply (witnessEndpoint_slotPowers_hasDerivAt m c hm hs).congr_of_eventuallyEq
  have hunit : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with t ht
    simpa only [Metric.mem_ball, dist_zero_right] using ht
  filter_upwards [hunit] with t ht
  let f (i : I) := t ^ m i * c i
  have hsum : Summable f := (hs.of_nonneg_of_le (fun i => norm_nonneg (f i)) (fun i => by
    rw [show f i = t ^ m i * c i from rfl, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht.le))).of_norm
  rw [show (∑' i : I, t ^ m i * c i) = ∑' i : I, f i from rfl, hsum.tsum_sigma]
  unfold sourceRGSourceOnlyIncrement
  apply tsum_congr
  intro r
  rw [(hsum.sigma_factor r).tsum_prod]
  apply tsum_congr
  intro d
  rw [tsum_fintype, Finset.mul_sum, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  apply Finset.sum_congr rfl
  intro S _
  rw [witnessEndpoint_vacuumContraction_scale]
  simp only [f, m, c]
  ring

end TiltedIsing.Impl.Transfer
