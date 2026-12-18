-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsCentralSector
public import TiltedIsing.Impl.Sector.FreeCentralSectorPressureGradient
import all TiltedIsing.Impl.RG.CoefficientRgFixedZeroBareC3
import all TiltedIsing.Impl.RG.CoefficientRgFixedZeroWeightChart
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import Mathlib.Tactic

/-! # Comparing the free pressures of two nearby liquid weights -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Set Transfer

private noncomputable def pressureCoordinates (v : Fin 3 → ℝ) : ℝ × ℝ :=
  (Real.log (v 1 / v 0), Real.log (v 2 / v 0))

private noncomputable def referencePressure (v : Fin 3 → ℝ) : ℝ :=
  Real.log (v 0) + freeSectorLogWeightPressure (pressureCoordinates v)

private theorem pressureCoordinates_liquid (w : LiquidHoneycombWeights) :
    pressureCoordinates (coefficientRgLiquidWeightCoordinates w) ∈ freeSectorLogWeightLiquidDomain := by
  change (Real.exp (Real.log (w.b / w.a)), Real.exp (Real.log (w.c / w.a))) ∈ freeSectorLiquidPairDomain
  rw [Real.exp_log (div_pos w.b_pos w.a_pos), Real.exp_log (div_pos w.c_pos w.a_pos)]
  change 0 < w.b / w.a ∧ 0 < w.c / w.a ∧
    1 < w.b / w.a + w.c / w.a ∧ w.b / w.a < 1 + w.c / w.a ∧ w.c / w.a < 1 + w.b / w.a
  refine ⟨div_pos w.b_pos w.a_pos, div_pos w.c_pos w.a_pos, ?_⟩
  rw [show (1 : ℝ) = w.a / w.a from (div_self w.a_pos.ne').symm, ← add_div, ← add_div, ← add_div]
  exact ⟨(div_lt_div_iff_of_pos_right w.a_pos).2 w.a_lt,
    (div_lt_div_iff_of_pos_right w.a_pos).2 w.b_lt,
    (div_lt_div_iff_of_pos_right w.a_pos).2 w.c_lt⟩

private theorem referencePressure_continuousOn (W : CoefficientRgCompactLiquidWeightSet) :
    ContinuousOn referencePressure (coefficientRgLiquidWeightCoordinates '' W.weights) := by
  let X := coefficientRgLiquidWeightCoordinates '' W.weights
  have ha : ContinuousOn (fun v : Fin 3 → ℝ => v 0) X := (continuous_apply 0).continuousOn
  have hpos {v} (hv : v ∈ X) : 0 < v 0 ∧ 0 < v 1 ∧ 0 < v 2 := coordinates_pos_of_mem W hv
  have ha₀ (v) (hv : v ∈ X) : v 0 ≠ 0 := (hpos hv).1.ne'
  have hb : ContinuousOn (fun v : Fin 3 → ℝ => Real.log (v 1 / v 0)) X :=
    ((continuous_apply 1).continuousOn.div ha ha₀).log
      (fun v hv => (div_pos (hpos hv).2.1 (hpos hv).1).ne')
  have hc : ContinuousOn (fun v : Fin 3 → ℝ => Real.log (v 2 / v 0)) X :=
    ((continuous_apply 2).continuousOn.div ha ha₀).log
      (fun v hv => (div_pos (hpos hv).2.2 (hpos hv).1).ne')
  have hdom : MapsTo pressureCoordinates X freeSectorLogWeightLiquidDomain := by
    rintro _ ⟨w, _, rfl⟩
    exact pressureCoordinates_liquid w
  exact (ha.log ha₀).add (freeSectorLogWeightPressure_contDiffOn.continuousOn.comp (hb.prodMk hc) hdom)

private theorem referencePressure_orientedFree (ρ : OpenDensitySimplex) :
    referencePressure (coefficientRgLiquidWeightCoordinates (coefficientRgOrientedFreeWeights ρ)) =
      Real.log (coefficientRgOrientedFreeWeights ρ).a + freeSectorPressure (openDensitySimplexReverse ρ) := by
  let σ := openDensitySimplexReverse ρ
  let w := coefficientRgOrientedFreeWeights ρ
  change Real.log w.a + freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates w) = _
  congr 1
  apply freeSectorLogWeightPressure_eq σ
  · change Real.exp (Real.log (w.b / w.a)) = freeWeights σ 1
    rw [Real.exp_log (div_pos w.b_pos w.a_pos)]
    change (densitySineWeight σ 1 / densitySineMaximum σ) /
      (densitySineWeight σ 0 / densitySineMaximum σ) = _
    rw [div_div_div_cancel_right₀ (densitySineMaximum_pos σ).ne']
    rfl
  · change Real.exp (Real.log (w.c / w.a)) = freeWeights σ 2
    rw [Real.exp_log (div_pos w.c_pos w.a_pos)]
    change (densitySineWeight σ 2 / densitySineMaximum σ) /
      (densitySineWeight σ 0 / densitySineMaximum σ) = _
    rw [div_div_div_cancel_right₀ (densitySineMaximum_pos σ).ne']
    rfl

/-- A small fixed-zero weight-ratio deviation gives a small free pressure
error in the canonical log gauge, uniformly on the two compact sets.
This includes the change of the normalization coefficient a
(Proposition 5.40 [`prop:fixed-zero-tuning`]; Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalFreePressureGauge_of_weightRatio
    (W : CoefficientRgCompactLiquidWeightSet) (K : Set OpenDensitySimplex) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d > (0 : ℝ), ∀ (w : W.weights) (ρ : K), coefficientRgLiquidWeightRatioDistance w.val ρ.val ≤ d →
      |(freeSectorPressure (openDensitySimplexReverse ρ.val) +
          Real.log (coefficientRgOrientedFreeWeights ρ.val).a) -
        (Real.log w.val.a + freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates w.val))| ≤ ε := by
  let u := coefficientRgOrientedFreeWeights
  have hu : Continuous (fun ρ => coefficientRgLiquidWeightCoordinates (u ρ)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact fixedZeroBaseWeight_continuous 2
    · exact fixedZeroBaseWeight_continuous 1
    · exact fixedZeroBaseWeight_continuous 0
  let U : CoefficientRgCompactLiquidWeightSet := ⟨W.weights ∪ u '' K, by
    rw [image_union, ← image_comp]
    exact W.coordinates_compact.union (hK.image hu)⟩
  have hcont := U.coordinates_compact.uniformContinuousOn_of_continuous (referencePressure_continuousOn U)
  obtain ⟨δ, hδ, hclose⟩ := (Metric.uniformContinuousOn_iff.mp hcont) ε hε
  refine ⟨δ / 4, by positivity, ?_⟩
  intro w ρ h
  let f := coefficientRgLiquidWeightCoordinates
  have hnorm : ‖f w.val - f (u ρ.val)‖ ≤ 2 * (δ / 4) := by
    obtain ⟨ha, hb, hc⟩ := fixedZeroWeightNormalized_bound w.val ρ.val
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    fin_cases i
    · exact ha.trans (mul_le_mul_of_nonneg_left h (by norm_num))
    · exact hb.trans (mul_le_mul_of_nonneg_left h (by norm_num))
    · exact hc.trans (h.trans (by linarith))
  have hd : dist (f (u ρ.val)) (f w.val) < δ := by
    rw [dist_comm, dist_eq_norm]
    exact hnorm.trans_lt (by linarith)
  have hcompare := hclose (f (u ρ.val)) (show f (u ρ.val) ∈ f '' U.weights from
      ⟨u ρ.val, Or.inr ⟨ρ.val, ρ.property, rfl⟩, rfl⟩)
    (f w.val) (show f w.val ∈ f '' U.weights from ⟨w.val, Or.inl w.property, rfl⟩) hd
  rw [dist_eq_norm, Real.norm_eq_abs, referencePressure_orientedFree, add_comm (Real.log _)] at hcompare
  exact hcompare.le

end TiltedIsing.Impl.RG.Packet3
