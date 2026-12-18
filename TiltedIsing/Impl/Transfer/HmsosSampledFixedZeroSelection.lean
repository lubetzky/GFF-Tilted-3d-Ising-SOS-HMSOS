-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledTuningWeights
public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
import TiltedIsing.Impl.RG.CoefficientRgFixedZeroExactChart
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedChartTransport
import TiltedIsing.Impl.RG.MatchedBulkFlowCompactBall
import TiltedIsing.Impl.Transfer.WitnessMovingCompactScale
import Mathlib.Tactic

/-! # The fixed-zero chart on the compact first step for every tuned output -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Set

/-- The compact weights used to lift arbitrary tuned outputs also contain
the requested compact weights and the weights of the Brouwer chart.
At any sufficiently small selected
`S.s, S.b`, the exact-zero and `C³` deviation estimates hold for the
literal physical setup of `S.exactZero` at each chart weight and parameter.
The compact set and scale cap precede the first step
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]; Proposition 5.42 [`prop:interacting-central-sector`]). -/
theorem hmsosI103SampledFixedZeroChart_of_compactDensities
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q)
    (extra : Set NormalizedLiquidWeight) (hExtra : IsCompact extra) :
    ∃ (Liq : CoefficientRgCompactLiquidWeightSet) (W : Set NormalizedLiquidWeight),
      IsCompact W ∧ extra ⊆ W ∧
      (∀ v : W, v.val.toLiquidHoneycombWeights ∈ Liq.weights) ∧
      ∃ (d₀ u : ℝ), 0 < d₀ ∧ 0 < u ∧
        (∀ ρ ∈ Q, ∀ w : LiquidHoneycombWeights,
          coefficientRgLiquidWeightRatioDistance w ρ ≤ d₀ →
          ∃ v : W, v.val.toLiquidHoneycombWeights = w) ∧
        ∀ {cap extExponent extBound : ℝ}
          (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound),
          S.s.val ≤ u → S.b.val ≤ u →
          ∃ (B : ℝ) (v : Q × DressedSourceParameter S.s.val S.b.val → W),
            0 < B ∧
            Continuous (fun t => coefficientRgLiquidWeightCoordinates
              (v t).val.toLiquidHoneycombWeights) ∧
            ∀ (ρ : Q) (y : DressedSourceParameter S.s.val S.b.val),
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
                      B * physicalChartParameterNorm y.val := by
  obtain ⟨Liq₀, W₀, hW₀, hW₀liq, d₀, hd₀, lift₀⟩ := hmsosI103CompactWeights_of_compactDensities Q hQ
  let W := W₀ ∪ extra
  let Liq : CoefficientRgCompactLiquidWeightSet :=
    ⟨Liq₀.weights ∪ NormalizedLiquidWeight.toLiquidHoneycombWeights '' extra, by
      rw [image_union, image_image]
      exact Liq₀.coordinates_compact.union
        (witnessNormalizedLiquidWeight_coordinates_compact extra hExtra)⟩
  have hWliq (v : W) : v.val.toLiquidHoneycombWeights ∈ Liq.weights := by
    rcases v.property with hv | hv
    · exact Or.inl (hW₀liq ⟨v.val, hv⟩)
    · exact Or.inr (mem_image_of_mem _ hv)
  have lift (ρ : OpenDensitySimplex) (hρ : ρ ∈ Q) (w : LiquidHoneycombWeights)
      (hw : coefficientRgLiquidWeightRatioDistance w ρ ≤ d₀) :
      ∃ v : W, v.val.toLiquidHoneycombWeights = w := by
    obtain ⟨v, hv⟩ := lift₀ ρ hρ w hw
    exact ⟨⟨v.val, Or.inl v.property⟩, hv⟩
  obtain ⟨r, hr, weight, hWeight, _, a, ha, hChart⟩ :=
    coefficientRgFixedZeroExactChart_of_isCompact Q hQ
  let _ : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let _ : CompactSpace (Metric.closedBall (0 : ℂ) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let chartWeights : CoefficientRgCompactLiquidWeightSet :=
    ⟨range weight, by rw [← range_comp]; exact isCompact_range hWeight⟩
  obtain ⟨M, hM, hRatio⟩ := coefficientRgFixedZeroWeightRatioDistance_uniform Q hQ chartWeights
  let u := min a (min 1 (d₀ / (M + 1)))
  have hM₁ : 0 < M + 1 := add_pos hM one_pos
  have hu : 0 < u := lt_min ha (lt_min one_pos (div_pos hd₀ hM₁))
  refine ⟨Liq, W, hW₀.union hExtra, subset_union_right, hWliq, d₀, u, hd₀, hu, lift, ?_⟩
  intro cap extExponent extBound S hs hb
  have hs₁ : S.s.val ≤ 1 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb₀ : S.b.val ≤ d₀ / (M + 1) :=
    hb.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨B, hB, hGeometry⟩ := hChart S.s S.b.val (hs.trans (min_le_left _ _))
    S.b.property (hb.trans (min_le_left _ _))
  let Y := DressedSourceParameter S.s.val S.b.val
  choose t ht hGeo using fun p : Q × Y => hGeometry p.1 p.2
  have htCont : Continuous t := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : Q × Y => (t p : ℂ))
    have h : Continuous (fun p : Q × Y => (S.s.val : ℂ) * p.2.val.1) :=
      continuous_const.mul ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)
    exact h.congr (fun p => (ht p).symm)
  have hLift (p : Q × Y) : ∃ v : W, v.val.toLiquidHoneycombWeights = weight (p.1, t p) := by
    obtain ⟨ρ, y⟩ := p
    obtain ⟨hy, hPoint, _, _, _⟩ := hGeo (ρ, y)
    let w := weight (ρ, t (ρ, y))
    let E := kasteleynDressedDispersionSourceData w
    let P := dressedSourceSetupAt E S.s y.val hy
    have hValue : kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ.val) =
        (S.s.val : ℂ) * y.val.1 := by
      have h := (physicalParameterLocalInverseData P.D P.p0 P.hp0).rightInverse _ hy
      change P.D.μ (physicalDispersionPlusPoint P) = _ at h
      rw [hPoint] at h
      exact (kasteleynBareDispersion_plane w _).symm.trans h
    have hMass : ‖(S.s.val : ℂ) * y.val.1‖ ≤ S.b.val := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg S.s.property.le]
      calc
        S.s.val * ‖y.val.1‖ ≤ 1 * ‖y.val.1‖ :=
          mul_le_mul_of_nonneg_right hs₁ (norm_nonneg _)
        _ ≤ physicalChartParameterNorm y.val := by
          rw [one_mul]
          exact (norm_fst_le _).trans (physicalChartParameter_norm_le_chartNorm _)
        _ ≤ S.b.val * S.s.val := y.property
        _ ≤ S.b.val := by simpa using mul_le_mul_of_nonneg_left hs₁ S.b.property.le
    have hClose : coefficientRgLiquidWeightRatioDistance w ρ.val ≤ d₀ := by
      calc
        _ ≤ M * ‖kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ.val)‖ :=
          hRatio ρ.val ρ.property w (mem_range_self (ρ, t (ρ, y)))
        _ ≤ M * S.b.val := by rw [hValue]; exact mul_le_mul_of_nonneg_left hMass hM.le
        _ ≤ (M + 1) * S.b.val := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          S.b.property.le
        _ ≤ d₀ := by
          rw [mul_comm]
          exact (le_div_iff₀ hM₁).mp hb₀
    exact lift ρ.val ρ.property w hClose
  choose v hv using hLift
  refine ⟨B, v, hB, (hWeight.comp (continuous_fst.prodMk htCont)).congr
    (fun p => congrArg coefficientRgLiquidWeightCoordinates (hv p).symm), ?_⟩
  intro ρ y
  obtain ⟨hy, hPoint, _, hZeros, hDeviation⟩ := hGeo (ρ, y)
  let v₀ := v (ρ, y)
  let w := weight (ρ, t (ρ, y))
  let E := kasteleynDressedDispersionSourceData w
  let P := dressedSourceSetupAt E S.s y.val hy
  let z : DressedSourceParameter (S.exactZero v₀).s₀.val (S.exactZero v₀).bStar :=
    ⟨y.val, by rw [S.s_eq v₀, S.b_eq v₀]; exact y.property⟩
  have hw : v₀.val.toLiquidHoneycombWeights = w := hv (ρ, y)
  have hSource : (S.exactZero v₀).source.toDressedDispersionSourceData = E :=
    dressedDispersionSourceData_eq_of_chart_eq ((S.chart_eq v₀).trans (congrArg kasteleynFamilyChart hw))
  have setup_congr (E' : DressedDispersionSourceData) (s : {x : ℝ // 0 < x})
      (hE' : E' = E) (hs : s = S.s)
      (hz : y.val ∈ physicalParameterChartDomain E'.chart.D (E'.chart.p 0) (E'.chart.simpleZero 0) s) :
      dressedSourceSetupAt E' s y.val hz = P := by
    subst E' s
    rfl
  have hSetup : sourceFastSetup (S.exactZero v₀).toFast z = P :=
    setup_congr _ _ hSource (S.s_eq v₀) _
  refine ⟨z, rfl, ?_, ?_⟩
  · have h := (physicalParameterLocalInverseData P.D P.p0 P.hp0).rightInverse _ hy
    change P.D.μ (physicalDispersionPlusPoint P) = _ at h
    rw [hPoint] at h
    rw [hw]
    exact (kasteleynBareDispersion_plane w _).symm.trans h
  · change (∀ k ∈ momentumSquare, physicalDressedDispersion (sourceFastSetup (S.exactZero v₀).toFast z) k = 0
      ↔ k = coefficientRgOrientedFermiMomentum ρ.val ∨ k = -coefficientRgOrientedFermiMomentum ρ.val) ∧ _
    rw [hSetup, hw]
    exact ⟨hZeros, hDeviation⟩

end TiltedIsing.Impl.Transfer
