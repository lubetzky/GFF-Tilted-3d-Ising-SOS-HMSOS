-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalDressedPoint
public import TiltedIsing.Impl.RG.CriticalFlowTunedDeterminants
import TiltedIsing.Impl.RG.CriticalFlowCanonicalFixedZeroWeight
import all TiltedIsing.Impl.RG.CriticalFlowTunedDeterminants
import all TiltedIsing.Impl.Transfer.HmsosSameZeroDeterminants
import Mathlib.Tactic

/-! # The determinant part of the canonical pressure on the fixed-weight member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Set Topology Transfer Weak51

/-- The fixed-weight member inherits the same-zero determinant data on a
compact interior density set. Its dispersion is the one in the member’s
native chart. Only the description of its dressed zero uses the density
chart (Theorem 5.39 [`thm:canonical-local-limit`]; Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem physicalPacketFive_canonicalTunedDispersion_on_member
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ (K : Set OpenDensitySimplex) (S d : ℝ), IsCompact K ∧ 0 < S ∧ 0 < d ∧
      ∀ {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S → b ≤ S →
      ∃ G > (0 : ℝ), ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        physicalChartParameterNorm y.val ≤ d →
        ∃ ρ ∈ K, PhysicalPacketFiveTunedDispersionAt ρ i.val
          (sourceFastSetup (P.fast i) y) (G * physicalChartParameterNorm y.val) := by
  obtain ⟨K, S₀, d, hK, hS₀, hd, hpoint⟩ := physicalPacketFive_canonicalDressedPoint_on_member W
  obtain ⟨S₁, hS₁, hc3⟩ := coefficientRgCanonicalDressedC3Deviation_of_prescribedPoint K hK
  refine ⟨K, min S₀ (min 1 S₁), d, hK, lt_min hS₀ (lt_min one_pos hS₁), hd, ?_⟩
  intro support s b P hs hb
  obtain ⟨G, hG, hGdata⟩ := hc3 s b
    (hs.trans ((min_le_right ..).trans (min_le_right ..))) P.hb
    (hb.trans ((min_le_right ..).trans (min_le_right ..)))
  refine ⟨G, hG, ?_⟩
  intro i y hy
  obtain ⟨ρ, hρ, hp⟩ := hpoint P (hs.trans (min_le_left ..))
    (hb.trans ((min_le_right ..).trans (min_le_left ..))) i y hy
  let Q := sourceFastSetup (P.fast i) y
  have hdom : y.val ∈ physicalParameterChartDomain
      (kasteleynDressedDispersionSourceData i.val).chart.D
      ((kasteleynDressedDispersionSourceData i.val).chart.p 0)
      ((kasteleynDressedDispersionSourceData i.val).chart.simpleZero 0) s :=
    Q.yInChart
  have hSetup : Q = dressedSourceSetupAt (kasteleynDressedDispersionSourceData i.val) s y.val hdom :=
    rfl
  obtain ⟨hzeros, hdev⟩ := hGdata ⟨ρ, hρ⟩ i.val y hdom (hSetup ▸ hp)
  rw [← hSetup] at hzeros hdev
  exact ⟨ρ, hρ, ⟨⟨P.O i y, (P.chart i y).2.2.1⟩, hzeros, hdev⟩⟩

/-- At the canonical matched members, the determinant pressure differs from
the same-zero free determinant pressure by at most a constant times the
cold scale. This is the scalar part of the same-zero estimate and applies
before choosing a torus or boundary character (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem physicalPacketFive_canonicalDeterminantPressure_on_member
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ (K : Set OpenDensitySimplex) (S : ℝ), IsCompact K ∧ 0 < S ∧
      ∀ {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S → b ≤ S →
      ∀ {C₀ c₀ Y : ℝ}, 0 < C₀ → 0 < c₀ → 0 < Y →
      ∃ C > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          physicalChartParameterNorm y.val ≤ Y * coefficientRgMovingScale C₀ c₀ β →
          let Q := sourceFastSetup (P.fast i) y
          ∃ ρ ∈ K,
            PhysicalPacketFiveTunedDispersionAt ρ i.val Q
              (C * coefficientRgMovingScale C₀ c₀ β) ∧
            |hmsosTunedDressedPressure Q -
              (freeSectorPressure (openDensitySimplexReverse ρ) +
                Real.log (coefficientRgOrientedFreeWeights ρ).a)| ≤
              C * coefficientRgMovingScale C₀ c₀ β := by
  obtain ⟨K, S, d, hK, hS, hd, hTune⟩ := physicalPacketFive_canonicalTunedDispersion_on_member W
  refine ⟨K, S, hK, hS, ?_⟩
  intro support s b P hs hb C₀ c₀ Y hC₀ hc₀ hY
  obtain ⟨G, hG, hTune⟩ := hTune P hs hb
  let C₁ := G * Y
  have hC₁ : 0 < C₁ := mul_pos hG hY
  obtain ⟨B, hB, hdet⟩ := packetFive_gridLogRatio_uniform_bound K hK hC₀ hc₀ hC₁
  refine ⟨max C₁ B, hC₁.trans_le (le_max_left ..), ?_⟩
  have hlim : Tendsto (fun β => Y * coefficientRgMovingScale C₀ c₀ β) atTop (𝓝 0) := by
    simpa only [coefficientRgMovingScale, mul_zero] using
      (firstBulkRate_tendsto_zero C₀ c₀ hc₀).const_mul Y
  have hsmall := hlim.eventually_le_const hd
  filter_upwards [hdet, hsmall] with β hdet hsmall
  intro i y hy Q
  let δ := coefficientRgMovingScale C₀ c₀ β
  have hδ : 0 ≤ δ := mul_nonneg hC₀.le (Real.exp_pos _).le
  have hsmall' : Y * δ ≤ d := hsmall
  obtain ⟨ρ, hρ, ⟨hchart, hzeros, hdev⟩⟩ := hTune i y (hy.trans hsmall')
  have ht : PhysicalPacketFiveTunedDispersionAt ρ i.val Q (C₁ * δ) := by
    refine ⟨hchart, hzeros, fun j hj k hk => (hdev j hj k hk).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hy hG.le
  have hcor := tunedDeterminantCorrection_norm_le ρ Q (hdet hρ ht)
  refine ⟨ρ, hρ, ⟨hchart, hzeros, fun j hj k hk => (ht.deviation j hj k hk).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) hδ)⟩, ?_⟩
  rw [packetFive_dressedPressure_eq_free_add_correction ht, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans (hcor.trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) hδ))

end TiltedIsing.Impl.RG.Packet3
