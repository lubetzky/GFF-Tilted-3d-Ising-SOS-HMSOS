-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosTunedLastModeGrid
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # The boundary-character estimate on a realized sampled family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter

set_option backward.isDefEq.respectTransparency false in
/-- Statement — the proof of Proposition 5.42 [`prop:interacting-central-sector`]. At the dispersion and bulk scalar
of the supplied sampled readouts, every boundary lift satisfies the
absolute determinant comparison. The rate dominates the tuning and
matched rates. The constants and temperature threshold precede the
parameter, weight, torus and character. The sampled readout premise
supplies the stopped history in the actual Fourier gauge. -/
theorem hmsosTunedBoundaryProductError_of_sampledStoppedReadoutsFor
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s lo : ℝ) (hs : 0 < s) (hlo : 0 < lo)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (Ready : ∀ (β : ℝ), β ∈ ((FH K hK).slice 0).betaRange →
      ∀ ξ : ℝ × ℝ, ξ ∈ (FH K hK).parameterRange → ∀ w : W,
        LastModeSampledNormalizationMember (F w) → Prop)
    (C : JetFlowConstants) (MP : CoefficientRgMatchedFlowParameters)
    (C₀ c₀ Cr Cu : ℝ) (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu)
    (hread : LastModeSampledStoppedReadoutsFor ((FH K hK).slice 0) W F lo Ready C
      (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu) :
    ∃ L β₀ : ℝ, 0 ≤ L ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ ((FH K hK).slice β).betaRange) →
        ∃ N : ℕ, ∀ ξ (hξ : ξ ∈ (FH K hK).parameterRange) (w : W)
          (m : LastModeSampledNormalizationMember (F w)),
          Ready β hb ξ hξ w m →
          let P := (F w).physicalSetup m.param
          let Δ := lastMode_sampledBulkScalar m.chart m.interaction m.history C.ρ C.cΓ m.ultravioletScalar
          let p := hmsosTunedDressedPressure P + Δ.re
          ∀ T (hT : T ∈ ((FH K hK).slice β).tori), N ≤ (T.scale : ℕ) → ∀ z : Circle × Circle,
            let y := hmsosTunedBoundaryEdgePhases z
            let J := torusFirstStepConvolutionFourierJacobian T y
            let G := freeSectorCharacterGrid T (freeSectorPeriodCharacter T z)
            let V := freeSectorVolume T
            ‖rgBerezin ((FH K hK).slice β) β hb ξ
                  (coefficientRgMemSliceParameterRange (FH K hK) hξ β) T hT
                  w.val.toLiquidHoneycombWeights y (hmsosTunedBoundaryEdgePhases_zero z) (fun _ => 0) -
                J⁻¹ * (Complex.exp ((V : ℂ) * Δ) *
                  (∏ u ∈ G, physicalDressedDispersion P (freeSectorPrincipalAngles u)))‖ ≤
              L * (coefficientRgMovingScale (max C₀ MP.Cd) (min c₀ MP.cd) β +
                Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)) * Real.exp (V * p) := by
  let δ := coefficientRgMovingScale MP.Cd MP.cd
  have hδ₀ (β : ℝ) : 0 ≤ δ β := mul_nonneg MP.Cd_pos.le (Real.exp_pos _).le
  obtain ⟨L, hL, hbulk⟩ := lastMode_fullProductError_of_sampledStoppedReadoutsFor
    ((FH K hK).slice 0) W hW F s lo hs hlo hscale hchart Ready C δ hδ₀
    (firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos) Cr Cu hCr hCu hread
  obtain ⟨b, hb⟩ := eventually_atTop.mp hbulk
  refine ⟨L, max 1 b, hL, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro β hβ hβrange
  obtain ⟨N, hN⟩ := hb β ((le_max_right _ _).trans hβ) hβrange
  refine ⟨N, ?_⟩
  intro ξ hξ w m hReady P Δ p T hT hsize z y J G V
  have hunit : IsUnitTwist y :=
    ⟨hmsosTunedBoundaryEdgePhases_zero z, norm_hmsosTunedBoundaryEdgePhases z 1,
      norm_hmsosTunedBoundaryEdgePhases z 2⟩
  have h := hN ξ hξ w m hReady T hT hsize y hunit
  have hV : V = (rgTorusVolume T : ℝ) := by
    let d := T.basis.a * T.basis.d - T.basis.b * T.basis.c
    have hd : (d : ℝ) = (T.basis.a : ℝ) * T.basis.d - (T.basis.b : ℝ) * T.basis.c := by
      simp only [d, Int.cast_sub, Int.cast_mul]
    dsimp only [V, rgTorusVolume, rgPeriodBasisVolume]
    rw [freeSectorVolume_eq_abs_det, ← hd, ← Int.cast_abs]
    change ((|d| : ℤ) : ℝ) = (d.natAbs : ℝ)
    simpa only [Int.cast_natCast] using
      congrArg (fun n : ℤ => (n : ℝ)) (Int.natCast_natAbs d).symm
  have hVc : (V : ℂ) = (rgTorusVolume T : ℂ) := by rw [hV, Complex.ofReal_natCast]
  have hp : dispersionPressure (rgDressedFourierDispersion P) + Δ.re = p :=
    hmsosCanonicalBulkExponent_eq_of_tunedDispersion P (rgDressedFourierDispersion P) Δ
      (fun k _ => rgDressedFourierDispersion_projection P k)
  have hβ₀ : 0 ≤ β := (zero_le_one.trans (le_max_left _ _)).trans hβ
  have hδ : δ β ≤ coefficientRgMovingScale (max C₀ MP.Cd) (min c₀ MP.cd) β := by
    dsimp only [δ, coefficientRgMovingScale]
    exact mul_le_mul (le_max_right _ _)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
        (Real.rpow_nonneg hβ₀ _))) (Real.exp_pos _).le (MP.Cd_pos.le.trans (le_max_right _ _))
  dsimp only [G]
  rw [hVc, hmsosTunedBoundaryProduct_eq_rgMomentumGrid, hV, ← hp]
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hδ le_rfl) hL) (Real.exp_pos _).le)

/-- Specialize the common boundary estimate to a selected sampled family. -/
theorem hmsosTunedBoundaryProductError_of_sampledStoppedReadouts
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s lo : ℝ) (hs : 0 < s) (hlo : 0 < lo)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (member : ∀ β : ℝ, β ∈ ((FH K hK).slice 0).betaRange →
      ∀ ξ : ℝ × ℝ, ξ ∈ (FH K hK).parameterRange → ∀ w : W,
        LastModeSampledNormalizationMember (F w))
    (C : JetFlowConstants) (MP : CoefficientRgMatchedFlowParameters)
    (C₀ c₀ Cr Cu : ℝ) (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu)
    (hread : LastModeSampledStoppedReadouts ((FH K hK).slice 0) W F lo member C
      (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu) :
    ∃ L β₀ : ℝ, 0 ≤ L ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ ((FH K hK).slice β).betaRange) →
        ∃ N : ℕ, ∀ ξ (hξ : ξ ∈ (FH K hK).parameterRange) (w : W),
          let m := member β hb ξ hξ w
          let P := (F w).physicalSetup m.param
          let Δ := lastMode_sampledBulkScalar m.chart m.interaction m.history C.ρ C.cΓ m.ultravioletScalar
          let p := hmsosTunedDressedPressure P + Δ.re
          ∀ T (hT : T ∈ ((FH K hK).slice β).tori), N ≤ (T.scale : ℕ) → ∀ z : Circle × Circle,
            let y := hmsosTunedBoundaryEdgePhases z
            let J := torusFirstStepConvolutionFourierJacobian T y
            let G := freeSectorCharacterGrid T (freeSectorPeriodCharacter T z)
            let V := freeSectorVolume T
            ‖rgBerezin ((FH K hK).slice β) β hb ξ
                  (coefficientRgMemSliceParameterRange (FH K hK) hξ β) T hT
                  w.val.toLiquidHoneycombWeights y (hmsosTunedBoundaryEdgePhases_zero z) (fun _ => 0) -
                J⁻¹ * (Complex.exp ((V : ℂ) * Δ) *
                  (∏ u ∈ G, physicalDressedDispersion P (freeSectorPrincipalAngles u)))‖ ≤
              L * (coefficientRgMovingScale (max C₀ MP.Cd) (min c₀ MP.cd) β +
                Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)) * Real.exp (V * p) := by
  let A := (FH K hK).slice 0
  let Ready β hβ ξ hξ w m := m = member β hβ ξ hξ w
  have hall : LastModeSampledStoppedReadoutsFor A W F lo Ready C
      (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
    filter_upwards [hread] with β hread
    intro hβ
    obtain ⟨N, hN⟩ := hread hβ
    refine ⟨N, fun ξ hξ w m hm => ?_⟩
    change m = member β hβ ξ hξ w at hm
    subst m
    exact hN ξ hξ w
  obtain ⟨L, β₀, hL, hβ₀, h⟩ := hmsosTunedBoundaryProductError_of_sampledStoppedReadoutsFor
    K hK W hW F s lo hs hlo hscale hchart Ready C MP C₀ c₀ Cr Cu hCr hCu hall
  refine ⟨L, β₀, hL, hβ₀, fun β hβ hb => ?_⟩
  obtain ⟨N, hN⟩ := h β hβ hb
  exact ⟨N, fun ξ hξ w => hN ξ hξ w _ rfl⟩

end TiltedIsing.Impl.Transfer
