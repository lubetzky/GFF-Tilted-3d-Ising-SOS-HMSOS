-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneTrimDifference
import all TiltedIsing.Impl.Reference.PositionPlaneTrimFamily
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic

/-! # Weighted plane Taylor branches under a change in field divisor -/

public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The plane Taylor branch respects weighted variation of the input and
comparison of the bounded reciprocal outgoing divisors. -/
theorem NativePositionTrim.planeMeasure_sub_tendsto_of_comparison
    {ι : Type*} {l : Filter ι} {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (b : trim.Branch) (hf : 0 < f)
    (R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ)
    (U V : ι → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    [∀ a, IsFiniteMeasure (U a).variation] [∀ a, IsFiniteMeasure (V a).variation]
    (hU : ∀ᶠ a in l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U a).variation) < ⊤)
    (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hV : ∀ᶠ a in l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V a).variation) ≤ M)
    (hComp : Tendsto (fun a =>
      ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U a - V a).variation) l (𝓝 0))
    (z z' : ι → ℂ) (hz : ∀ a, ‖z a‖ ≤ 2) (hz' : ∀ a, ‖z' a‖ ≤ 2)
    (hZ : Tendsto (fun a => ‖z a - z' a‖) l (𝓝 0)) :
    Tendsto (fun a => ∫⁻ x, referencePlanar_steinerWeight κ ((R/2) • x)
      ∂(z a^(f/2) • trim.measure nativePositionTrimGeometryP (U a) b -
        z' a^(f/2) • trim.measure nativePositionTrimGeometryP (V a) b).variation) l (𝓝 0) := by
  let X := (Fin f ⊕ Fin m) → ℝ × ℝ
  let S (W : VectorMeasure X ℂ) := trim.measure nativePositionTrimGeometryP W b
  let w (x : X) := referencePlanar_steinerWeight κ (R • x)
  let w' (x : X) := referencePlanar_steinerWeight κ ((R/2) • x)
  let p := ordinaryJetOrder (trim.directions b) - ordinaryJetOrder dirs
  let C := ENNReal.ofReal (R⁻¹^p * nativePositionPlaneTrimCost κ p)
  let B := ENNReal.ofReal ((2 : ℝ)^(f/2))
  have hBranch (W : VectorMeasure X ℂ) [IsFiniteMeasure W.variation] :
      (∫⁻ x, w' x ∂(S W).variation) ≤ C * ∫⁻ x, w x ∂W.variation := by
    obtain ⟨k, _, hk, h⟩ := positionTrim_planeBranch trim b hf R κ hR hκ W
    have hkp : k = p := by dsimp only [p]; omega
    rw [hkp] at h
    exact h
  have hPow : Tendsto (fun a => ‖z a^(f/2) - z' a^(f/2)‖ₑ) l (𝓝 0) := by
    have hUniform := (isCompact_closedBall (0 : ℂ) 2).uniformContinuousOn_of_continuous
      ((continuous_id.pow (f/2)).continuousOn)
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    let E := min ε 1
    have hE : E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hE' : 0 < E.toReal := ENNReal.toReal_pos (lt_min hε zero_lt_one).ne' hE
    obtain ⟨δ, hδ, hδ'⟩ := uniformContinuousOn_iff.mp hUniform E.toReal hE'
    filter_upwards [hZ.eventually (gt_mem_nhds hδ)] with a ha
    have ht := hδ' (z a) (mem_closedBall_zero_iff.mpr (hz a))
      (z' a) (mem_closedBall_zero_iff.mpr (hz' a)) (by rwa [dist_eq_norm])
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal ((by simpa only [dist_eq_norm, Pi.pow_apply, id_eq] using ht) :
      ‖z a^(f/2) - z' a^(f/2)‖ < E.toReal).le).trans
      (by rw [ENNReal.ofReal_toReal hE]; exact min_le_left _ _)
  have h₁ := ENNReal.Tendsto.const_mul (a := B*C) hComp (Or.inr (by dsimp [B, C]; finiteness))
  have h₂ := ENNReal.Tendsto.mul_const (b := C*M) hPow (Or.inr (by dsimp [C]; finiteness))
  have hUpper := h₁.add h₂
  simp only [zero_mul, mul_zero, add_zero] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hU, hV] with a ha hb
  haveI : IsFiniteMeasure (U a - V a).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  change (∫⁻ x, w' x ∂(z a^(f/2) • S (U a) - z' a^(f/2) • S (V a)).variation) ≤ _
  have he : z a^(f/2) • S (U a) - z' a^(f/2) • S (V a) =
      z a^(f/2) • S (U a - V a) + (z a^(f/2)-z' a^(f/2)) • S (V a) := by
    rw [show S (U a - V a) = S (U a) - S (V a) from
      trim.plane_measure_sub_of_weighted R κ hR hκ (U a) (V a) ha (hb.trans_lt hM.lt_top) b,
      smul_sub, sub_smul]
    abel
  rw [he]
  refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans ?_
  simp only [lintegral_add_measure, VectorMeasure.variation_smul, lintegral_smul_measure,
    ENNReal.smul_def, smul_eq_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    refine mul_le_mul' ?_ (hBranch (U a - V a))
    change ‖z a^(f/2)‖ₑ ≤ B
    rw [← ofReal_norm, norm_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hz a) _)
  · exact mul_le_mul' le_rfl ((hBranch (V a)).trans (mul_le_mul' le_rfl hb))

end TiltedIsing.Impl.Reference.Packet7R1
