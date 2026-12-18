-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitMovingWitness
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroExactChart
import TiltedIsing.Impl.RG.DressedDispersionSourceFixedSpatialContinuity

/-! # The prescribed-zero weight curve in the member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Set Transfer Weak51

/-- Radius of the chart selected on the compact density set. -/
@[expose] noncomputable def fixedZeroExactChartRadius (Q : Set OpenDensitySimplex)
    (hQ : IsCompact Q) : ℝ :=
  (coefficientRgFixedZeroExactChart_of_isCompact Q hQ).choose

/-- The selected chart has positive radius. -/
theorem fixedZeroExactChartRadius_pos (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) :
    0 < fixedZeroExactChartRadius Q hQ :=
  (coefficientRgFixedZeroExactChart_of_isCompact Q hQ).choose_spec.choose

/-- The original exact chart evaluated at a density and scaled value jet. -/
@[expose] noncomputable def fixedZeroExactChartWeight (Q : Set OpenDensitySimplex)
    (hQ : IsCompact Q) :
    Q × Metric.closedBall (0 : ℂ) (fixedZeroExactChartRadius Q hQ) → LiquidHoneycombWeights :=
  (coefficientRgFixedZeroExactChart_of_isCompact Q hQ).choose_spec.choose_spec.choose

/-- The selected weight chart is continuous in liquid weight coordinates. -/
theorem fixedZeroExactChartWeight_continuous (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) :
    Continuous (fun x => coefficientRgLiquidWeightCoordinates (fixedZeroExactChartWeight Q hQ x)) :=
  (coefficientRgFixedZeroExactChart_of_isCompact Q hQ).choose_spec.choose_spec.choose_spec.1

/-- A zero value jet gives the oriented free weights at the prescribed density. -/
theorem fixedZeroExactChartWeight_zero (Q : Set OpenDensitySimplex) (hQ : IsCompact Q)
    (ρ : Q) :
    fixedZeroExactChartWeight Q hQ (ρ,
      ⟨0, Metric.mem_closedBall_self (fixedZeroExactChartRadius_pos Q hQ).le⟩) =
      coefficientRgOrientedFreeWeights ρ :=
  (coefficientRgFixedZeroExactChart_of_isCompact Q hQ).choose_spec.choose_spec.choose_spec.2.1 ρ

/-- Compact liquid weights consisting of the entire image of the selected chart. -/
@[expose] noncomputable def fixedZeroExactChartWeightSet (Q : Set OpenDensitySimplex)
    (hQ : IsCompact Q) : CoefficientRgCompactLiquidWeightSet := by
  let _ : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let _ : CompactSpace (Metric.closedBall (0 : ℂ) (fixedZeroExactChartRadius Q hQ)) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine ⟨range (fixedZeroExactChartWeight Q hQ), ?_⟩
  rw [← range_comp]
  exact isCompact_range (fixedZeroExactChartWeight_continuous Q hQ)

/-- The exact chart lifted into its image. -/
@[expose] noncomputable def fixedZeroExactChartCurve (Q : Set OpenDensitySimplex)
    (hQ : IsCompact Q) :
    Q × Metric.closedBall (0 : ℂ) (fixedZeroExactChartRadius Q hQ) →
      (fixedZeroExactChartWeightSet Q hQ).weights :=
  fun x => ⟨fixedZeroExactChartWeight Q hQ x, mem_range_self x⟩

/-- Every trial parameter on the fixed-zero weight curve uses the physical
setup from the supplied member. The compact weights and cap are
fixed by the exact chart before selecting the common pressure member. The final deviation is
linear in the trial parameter, so the same estimate applies to a small
Brouwer point once the matching map is controlled along the curve
(Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem physicalPacketFive_tunedGeometry_exactChart
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) :
    let W := fixedZeroExactChartWeightSet Q hQ
    let r := fixedZeroExactChartRadius Q hQ
    let ω := fixedZeroExactChartCurve Q hQ
    ∃ cap : ℝ, 0 < cap ∧
      ∀ {support : ℝ} {s : {u : ℝ // 0 < u}} {b : ℝ}
        (P : VacuumPacketOneMember W support s b), s.val ≤ cap → b ≤ cap →
      ∃ (B : ℝ) (w : Q × DressedSourceParameter s.val b → W.weights),
        0 < B ∧ Continuous (fun x => coefficientRgLiquidWeightCoordinates (w x).val) ∧
        (∀ (ρ : Q) (y : DressedSourceParameter s.val b),
          ∃ z : Metric.closedBall (0 : ℂ) r, (z : ℂ) = (s.val : ℂ) * y.val.1 ∧
            w (ρ, y) = ω (ρ, z)) ∧
        ∀ (ρ : Q) (y : DressedSourceParameter s.val b),
          let i := w (ρ, y)
          let D := sourceFastSetup (P.fast i) y
          physicalDispersionPlusPoint D = physicalPlaneToComplex (coefficientRgOrientedFermiMomentum ρ.val) ∧
          physicalDispersionLinearCoefficient D = bareGradientCoordinates (kasteleynBareDispersion i.val)
            (physicalPlaneToComplex (coefficientRgOrientedFermiMomentum ρ.val)) - y.val.2 ∧
          kasteleynSymbol i.val (coefficientRgOrientedFermiMomentum ρ.val) = (s.val : ℂ) * y.val.1 ∧
          (∀ k ∈ momentumSquare, physicalDressedDispersion D k = 0 ↔
            k = coefficientRgOrientedFermiMomentum ρ.val ∨ k = -coefficientRgOrientedFermiMomentum ρ.val) ∧
          ∀ j : ℕ, j ≤ 3 → ∀ k ∈ momentumSquare,
            coefficientRgLiquidWeightRatioDistance i.val ρ.val +
              CoefficientRgDressedDispersionC3Deviation D ρ.val j k ≤ B * physicalChartParameterNorm y.val := by
  obtain ⟨cap, hcap, hGeometry⟩ :=
    (coefficientRgFixedZeroExactChart_of_isCompact Q hQ).choose_spec.choose_spec.choose_spec.2.2
  let ω := fixedZeroExactChartCurve Q hQ
  have hw := fixedZeroExactChartWeight_continuous Q hQ
  refine ⟨cap, hcap, ?_⟩
  intro support s b P hs hb
  obtain ⟨B, hB, hGeo⟩ := hGeometry s b hs P.hb hb
  let Y := DressedSourceParameter s.val b
  choose z hz hTrial using fun x : Q × Y => hGeo x.1 x.2
  have hzContinuous : Continuous z := by
    apply continuous_induced_rng.mpr
    change Continuous fun x : Q × Y => (z x : ℂ)
    exact (continuous_const.mul ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)).congr
      (fun x => (hz x).symm)
  let w (x : Q × Y) := ω (x.1, z x)
  refine ⟨B, w, hB, hw.comp (continuous_fst.prodMk hzContinuous),
    fun ρ y => ⟨z (ρ, y), hz (ρ, y), rfl⟩, ?_⟩
  intro ρ y i D
  obtain ⟨hy, hPoint, hLinear, hZeros, hDeviation⟩ := hTrial (ρ, y)
  let A := kasteleynDressedDispersionSourceData i.val
  let D₀ := dressedSourceSetupAt A s y.val hy
  have hSame : D = D₀ := rfl
  have hValue : D₀.D.μ (physicalDispersionPlusPoint D₀) = (s.val : ℂ) * y.val.1 :=
    (physicalParameterLocalInverseData D₀.D D₀.p0 D₀.hp0).rightInverse _ hy
  change physicalDispersionPlusPoint D₀ = physicalPlaneToComplex (coefficientRgOrientedFermiMomentum ρ.val) at hPoint
  rw [hPoint] at hValue
  rw [hSame]
  exact ⟨hPoint, hLinear, (kasteleynBareDispersion_plane i.val _).symm.trans hValue, hZeros, hDeviation⟩

end TiltedIsing.Impl.RG.Packet3
