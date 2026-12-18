-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosLeafCompactWeights
public import TiltedIsing.Impl.RG.CoefficientRgStatementsCentralSector
public import TiltedIsing.Impl.RG.UniformSimpleZeroBounds
import TiltedIsing.Impl.RG.CoefficientRgSectorUniformLogWeights
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # Compact weight selection before the shared tuning parameters -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter Topology
open scoped Topology

/-- A compact density set determines one compact liquid weight set and a
positive ratio radius. The set covers every weight in that radius of any
free weight in the density set (Proposition 5.40 [`prop:fixed-zero-tuning`]; Proposition 5.42 [`prop:interacting-central-sector`]).
The first-step constructor can use this compact set before choosing its
cutoff, the matched parameters, and the temperature rates. -/
theorem hmsosI103CompactWeights_of_compactDensities
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) :
    ∃ (Liq : CoefficientRgCompactLiquidWeightSet) (W : Set NormalizedLiquidWeight),
      IsCompact W ∧ (∀ v : W, v.val.toLiquidHoneycombWeights ∈ Liq.weights) ∧
      ∃ (d₀ : ℝ), 0 < d₀ ∧ ∀ ρ ∈ Q, ∀ w : LiquidHoneycombWeights,
        coefficientRgLiquidWeightRatioDistance w ρ ≤ d₀ →
        ∃ v : W, v.val.toLiquidHoneycombWeights = w := by
  let f (ρ : OpenDensitySimplex) :=
    coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)
  let U := f '' Q
  have hU : IsCompact U := hQ.image continuous_coefficientRgFreeLogWeights
  have hliquid : U ⊆ coefficientRgLiquidLogDomain := by
    rintro _ ⟨ρ, _, rfl⟩
    let w := coefficientRgOrientedFreeWeights ρ
    change 1 < Real.exp (Real.log (w.b / w.a)) + Real.exp (Real.log (w.c / w.a)) ∧
      Real.exp (Real.log (w.b / w.a)) < 1 + Real.exp (Real.log (w.c / w.a)) ∧
      Real.exp (Real.log (w.c / w.a)) < 1 + Real.exp (Real.log (w.b / w.a))
    rw [Real.exp_log (div_pos w.b_pos w.a_pos), Real.exp_log (div_pos w.c_pos w.a_pos),
      ← add_div, ← div_self w.a_pos.ne', ← add_div, ← add_div]
    exact ⟨div_lt_div_of_pos_right w.a_lt w.a_pos, div_lt_div_of_pos_right w.b_lt w.a_pos,
      div_lt_div_of_pos_right w.c_lt w.a_pos⟩
  obtain ⟨r, hr, hsub⟩ := hU.exists_cthickening_subset_open
    isOpen_coefficientRgLiquidLogDomain hliquid
  obtain ⟨Liq, hLiq⟩ := coefficientRgCompactLiquidWeightSet_of_logChart
    (Metric.cthickening r U) (Metric.isCompact_of_isClosed_isBounded
      Metric.isClosed_cthickening hU.isBounded.cthickening) hsub
  let lift (w : LiquidHoneycombWeights) : NormalizedLiquidWeight :=
    ⟨(w.a, w.b, w.c), w.a_pos, w.b_pos, w.c_pos, w.a_lt, w.b_lt, w.c_lt, w.max_eq_one⟩
  have hlift (w : LiquidHoneycombWeights) : (lift w).toLiquidHoneycombWeights = w := by
    cases w
    rfl
  have hc : IsCompact (lift '' Liq.weights) := by
    apply IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [Set.image_image]
    let coords (z : Fin 3 → ℝ) : ℝ × ℝ × ℝ := (z 0, z 1, z 2)
    have hcoords : Continuous coords :=
      (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
    convert Liq.coordinates_compact.image hcoords using 1
    rw [Set.image_image]
    rfl
  obtain ⟨m, hm, U', _, hQU', hmargin⟩ := coefficientRgFreeWeightRatios_uniform_of_isCompact Q hQ
  let d₀ := min m (r * m / 2)
  refine ⟨Liq, lift '' Liq.weights, hc, ?_, d₀, lt_min hm (by positivity), ?_⟩
  · rintro ⟨_, w, hw, rfl⟩
    simpa only [hlift] using hw
  · intro ρ hρ w hd
    obtain ⟨h₁, h₂⟩ := hmargin ρ (hQU' hρ)
    have hnear : ‖coefficientRgLogLiquidCoordinates w - f ρ‖ ≤ r := by
      refine (coefficientRgLogLiquidCoordinates_sub_le_of_ratioDistance w ρ hm h₁ h₂
        (hd.trans (min_le_left _ _))).trans ?_
      have hratio : coefficientRgLiquidWeightRatioDistance w ρ / m ≤ r / 2 := by
        apply (div_le_iff₀ hm).mpr
        rw [show r / 2 * m = r * m / 2 by ring]
        exact hd.trans (min_le_right _ _)
      linarith
    have hchart : coefficientRgLogLiquidCoordinates w ∈ Metric.cthickening r U :=
      Metric.closedBall_subset_cthickening (Set.mem_image_of_mem f hρ) r
        (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hnear)
    exact ⟨⟨lift w, ⟨w, (hLiq w).mpr hchart, rfl⟩⟩, hlift w⟩

/-- The same preselected compact set lifts every weight satisfying the
native rate bound. The choice of compact weights precedes all three
tuning constants. Only the eventual temperature threshold uses them. -/
theorem hmsosI103SampledTuningWeightLifts
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) :
    ∃ (Liq : CoefficientRgCompactLiquidWeightSet) (W : Set NormalizedLiquidWeight),
      IsCompact W ∧ (∀ v : W, v.val.toLiquidHoneycombWeights ∈ Liq.weights) ∧
      ∀ C₀ c₀ C₁ : ℝ, 0 < c₀ →
        ∀ᶠ β : ℝ in atTop, ∀ ρ ∈ Q, ∀ w : LiquidHoneycombWeights,
          coefficientRgLiquidWeightRatioDistance w ρ ≤ C₁ * coefficientRgMovingScale C₀ c₀ β →
          ∃ v : W, v.val.toLiquidHoneycombWeights = w := by
  obtain ⟨Liq, W, hW, hLiq, d₀, hd₀, lift⟩ := hmsosI103CompactWeights_of_compactDensities Q hQ
  refine ⟨Liq, W, hW, hLiq, ?_⟩
  intro C₀ c₀ C₁ hc₀
  have hrate : Tendsto (fun β => C₁ * coefficientRgMovingScale C₀ c₀ β) atTop (𝓝 0) := by
    simpa only [coefficientRgMovingScale, mul_zero] using
      (firstBulkRate_tendsto_zero C₀ c₀ hc₀).const_mul C₁
  filter_upwards [hrate.eventually_le_const hd₀] with β hβ
  intro ρ hρ w hw
  exact lift ρ hρ w (hw.trans hβ)

/-- At the native rates, every eligible tuned output admits a lift to a
single compact set selected from the density domain before the tuple. -/
theorem hmsosI103TunedOutputWeightLifts
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) :
    ∃ (Liq : CoefficientRgCompactLiquidWeightSet) (W : Set NormalizedLiquidWeight),
      IsCompact W ∧ (∀ v : W, v.val.toLiquidHoneycombWeights ∈ Liq.weights) ∧
      ∀ (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ), 0 < c₀ →
        ∀ᶠ β : ℝ in atTop, ∀ (hb : β ∈ (F.slice β).betaRange)
          (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange) (ρ : OpenDensitySimplex), ρ ∈ Q →
          ∀ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
            CoefficientRgTunedOutput (F.slice β) β hb ξ
              (coefficientRgMemSliceParameterRange F hξ β)
              MP ρ (max C₀ MP.Cd) (min c₀ MP.cd) C₁ w P →
            ∃ v : W, v.val.toLiquidHoneycombWeights = w := by
  obtain ⟨Liq, W, hW, hLiq, lift⟩ := hmsosI103SampledTuningWeightLifts Q hQ
  refine ⟨Liq, W, hW, hLiq, ?_⟩
  intro MP C₀ c₀ C₁ hc₀
  have hZero : ((0, 0) : ℝ × ℝ) ∈ momentumSquare :=
    ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
      ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩
  filter_upwards [lift (max C₀ MP.Cd) (min c₀ MP.cd) C₁ (lt_min hc₀ MP.cd_pos)] with β hLift
  intro hb ξ hξ ρ hρ w P hTuned
  refine hLift ρ hρ w ?_
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hTuned.2.2 0 (by norm_num) _ hZero)

end TiltedIsing.Impl.Transfer
