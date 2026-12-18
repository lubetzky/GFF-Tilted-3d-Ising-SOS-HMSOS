-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledTuningChart

/-! # The Brouwer chart on the selected first-step record -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- A fixed-zero weight chart and the physical cutoffs of the selected
first step furnish the tuning chart on that very record. The cutoff at
`(ρ, y)` is evaluated at the chart's weight and the same `y`
(the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem hmsosI103SampledTuningChart_of_selectedCutoffs
    {Q : Set OpenDensitySimplex} {W : Set NormalizedLiquidWeight}
    {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound)
    (D : ∀ w : W, DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar →
      AdaptedInfraredCutoffData)
    (hD : ∀ w y, S2PhysicalChart (S.exactZero w).toFast y (D w y))
    (B : ℝ) (hB : 0 < B)
    (v : Q × DressedSourceParameter S.s.val S.b.val → W)
    (hv : Continuous (fun t => coefficientRgLiquidWeightCoordinates
      (v t).val.toLiquidHoneycombWeights))
    (hChart : ∀ (ρ : Q) (y : DressedSourceParameter S.s.val S.b.val),
      let w := v (ρ, y)
      ∃ z : DressedSourceParameter (S.exactZero w).s₀.val (S.exactZero w).bStar,
        z.val = y.val ∧
        let P := sourceFastSetup (S.exactZero w).toFast z
        kasteleynSymbol w.val.toLiquidHoneycombWeights (coefficientRgOrientedFermiMomentum ρ.val) =
          (S.s.val : ℂ) * y.val.1 ∧
        (∀ k ∈ momentumSquare, physicalDressedDispersion P k = 0 ↔
          k = coefficientRgOrientedFermiMomentum ρ.val ∨
            k = -coefficientRgOrientedFermiMomentum ρ.val) ∧
        ∀ j : ℕ, j ≤ 3 → ∀ k ∈ momentumSquare,
          coefficientRgLiquidWeightRatioDistance w.val.toLiquidHoneycombWeights ρ.val +
            CoefficientRgDressedDispersionC3Deviation P ρ.val j k ≤
              B * physicalChartParameterNorm y.val) :
    ∃ A : HmsosI103SampledTuningChartAt Q S,
      A.weight = v ∧ A.deviationBound = B ∧ ∀ t, A.cutoff t = D (A.weight t) (A.parameter t) := by
  classical
  choose parameter hParam hGeo using fun t : Q × DressedSourceParameter S.s.val S.b.val =>
    hChart t.1 t.2
  exact ⟨{
    deviationBound := B
    deviationBound_pos := hB
    weight := v
    weight_continuous := hv
    parameter := parameter
    parameter_eq := hParam
    cutoff := fun t => D (v t) (parameter t)
    physical_chart := fun t => hD (v t) (parameter t)
    symbol_at_prescribed := fun t => (hGeo t).1
    zeros := fun t => (hGeo t).2.1
    deviation := fun t => (hGeo t).2.2 }, rfl, rfl, fun _ => rfl⟩

end TiltedIsing.Impl.Transfer
