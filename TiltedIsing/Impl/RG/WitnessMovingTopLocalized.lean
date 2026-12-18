-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingDiagSeedMax
public import TiltedIsing.Impl.RG.WitnessMovingScaledWitness
import TiltedIsing.Impl.Transfer.HmsosWitnessTailVacuumDegree
import all TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
import Mathlib.Tactic

/-! # The localized frame and the shared exponent, exposing `B.Supports -> B'.Supports`

Copies of `packet6MovingMemberNumeratorOn_of_localizedFrameSeedOn` and `packet6_cardAndWitness_sharedExponent_of_localizedSeed` whose conclusions also return the implication
`B.Supports E s -> B'.Supports E s` for the localized frame `B'` (the original proofs already derive
it and discard it). Needed to apply the diagonal seed AT `B'` together with the normalization
theorem `packet6MovingCanonicalNormalizationOn_of_framedSeedOn`. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Reserve the degrees of the localized forcing before the first-step family is fixed; at any
`aQ, cQ` above the spatial and degree reserves of the new frame `B'`, the diagonal seed at `B'` gives
the diagonal member numerator at the bulk scalar of the ORIGINAL flow `B.flow`. -/
theorem packet6MovingMemberNumeratorOn_of_localizedFrameSeedOn_plus :
    ∃ κMax > 0,
    ∀ (F : TemperatureIndexedFamily (ℝ × ℝ)) (hH : 0 < F.shapeConstant)
      (B : LastModeSampledFrameCalculus F.shapeConstant), B.flow.κ ≤ κMax →
    ∃ B' : LastModeSampledFrameCalculus F.shapeConstant,
      B'.lo = B.lo ∧ B'.flow.κ = B.flow.κ ∧ B'.flow.cΓ = B.flow.cΓ ∧
    (∀ {W' : Set NormalizedLiquidWeight} (E' : W' → DressedDispersionSourceExactZeroFamily)
      (s' : {x : ℝ // 0 < x}), B.Supports E' s' → B'.Supports E' s') ∧
    ∀ (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
      (E : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x}),
    (∀ w, (E w).s₀.val = s.val) →
    (∀ w, (E w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
    ∀ (cut : W → TorusFirstStepCutoff) (aQ cQ : ℝ),
    B.Supports E s →
    B'.flow.κ * Real.sqrt s.val ≤ aQ →
    2 * (B'.flow.ρ * Real.sqrt s.val) ≤ cQ →
    ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ),
      0 < uvRate → 0 ≤ amplitude → 0 ≤ Cuv →
    ∀ (Ready : ∀ (β : ℝ), β ∈ (F.slice β).betaRange → ∀ ξ : ℝ × ℝ,
      ξ ∈ (F.slice β).parameterRange → ∀ w : W, LastModeSampledNormalizationMember (E w) → Prop),
    Packet6MovingMarkedSeedOn F.slice F.shapeConstant W E s cut B' MP uvRate amplitude Cuv Ready →
    Packet6MovingMemberNumeratorOn F.slice W E cut B.flow aQ cQ Ready := by
  obtain ⟨_, _, κMax, _, _, hκMax, forcing, prepare⟩ := witnessSampledFrameCalculus_with_localizedForcing
  refine ⟨κMax, hκMax, ?_⟩
  intro F hH B hκ
  obtain ⟨B', hlo, hBκ, _, hGram, hReserve, supports⟩ := prepare B hκ
  refine ⟨B', hlo, hBκ, hGram, fun E' s' h => supports E' s' h, ?_⟩
  intro W hW E s hscale hchart cut aQ cQ hB hSpatial hDegree MP uvRate amplitude Cuv hRate hAmp hCuv
    Ready hSeed
  obtain ⟨r, Cforce, hr, _, _, hForcing⟩ := forcing B'.flow hReserve s.val s.property
  have hshape : ∀ β, β ∈ (F.slice β).betaRange → ∀ T ∈ (F.slice β).tori,
      rgTorusShapeNorm T ≤ F.shapeConstant := fun β hβ T hT =>
    ((F.slice β).bounded_shape T hT).trans (F.shapeConstant_bound β hβ)
  obtain ⟨C, hC, hNum⟩ := packet6MovingMemberNumeratorOn_of_framedSeedOn F.slice F.shapeConstant hH
    hshape W hW E s hscale hchart B' r Cforce hr hForcing cut aQ cQ (supports E s hB) hSpatial
    hDegree MP uvRate amplitude Cuv hRate hAmp hCuv Ready hSeed
  refine ⟨C, hC, hNum.mono fun β hβ hb => ?_⟩
  obtain ⟨N, hN⟩ := hβ hb
  refine ⟨N, fun ξ hξ w M hReady => ?_⟩
  have hScalar : lastMode_sampledBulkScalar M.chart M.interaction M.history
      B'.flow.ρ B'.flow.cΓ M.ultravioletScalar =
      lastMode_sampledBulkScalar M.chart M.interaction M.history
        B.flow.ρ B.flow.cΓ M.ultravioletScalar := by
    rw [hGram]
    exact lastMode_sampledBulkScalar_eq_of_degree _ _ _
      (zero_lt_one.trans_le B'.flow.rho_ge_one) (zero_lt_one.trans_le B.flow.rho_ge_one) _ _
  have hRead := hN ξ hξ w M hReady
  dsimp only at hRead ⊢
  rwa [hScalar] at hRead

set_option backward.isDefEq.respectTransparency false in
/-- The statement and the witness at one exponent `a`. Constants, in order: `capW, κMark, κMax`
(before the frame), the frame `B` with `κ_B ≤ min κMark κMax` and its localization `B'`, then the
first step. -/
theorem packet6_cardAndWitness_sharedExponent_of_localizedSeed_plus
    [LinearOrder FieldOccurrence]
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (c : ℝ) (hc : 0 < c) (γ row : ℝ) (hγ : 0 < γ) (hrow : 0 < row) :
    ∃ capW > 0, ∃ κ₀ > 0,
    ∀ (B : LastModeSampledFrameCalculus (max 1 F.D.shapeConstant)), B.flow.κ ≤ κ₀ →
    ∃ B' : LastModeSampledFrameCalculus (max 1 F.D.shapeConstant),
      B'.lo = B.lo ∧ B'.flow.κ = B.flow.κ ∧ B'.flow.cΓ = B.flow.cΓ ∧
    (∀ {W' : Set NormalizedLiquidWeight} (E' : W' → DressedDispersionSourceExactZeroFamily)
      (s' : {x : ℝ // 0 < x}), B.Supports E' s' → B'.Supports E' s') ∧
    ∀ (d : ℝ) (hd : 0 < d), d ≤ capW →
    ∀ (s : {x : ℝ // 0 < x}) (E : K → DressedDispersionSourceExactZeroFamily),
      s.val ≤ 1 → γ * s.val ≤ d →
      (∀ w, (E w).s₀.val = s.val) →
      (∀ w, (E w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
      (∀ w, firstStepFamilyMovingSupportConstant (E w).source * s.val ≤ d) →
      ∀ Mrow : ℝ, 0 < Mrow →
      (∀ (w : K) (z : DressedSourceParameter (E w).toFast.toSmall.s₀.1 (E w).toFast.toSmall.bStar),
        Summable (fun x => firstIntegrationSpatialWeight (row * Real.sqrt s.val) x *
          ‖dressedSourceFastSpatialMatrixElement (E w).toFast z x‖) ∧
        firstStepPlanarWeightedNorm (row * Real.sqrt s.val)
          (dressedSourceFastSpatialMatrixElement (E w).toFast z) ≤ Mrow) →
      B.Supports E s →
      2 * (B'.flow.ρ * Real.sqrt s.val) ≤ c →
      ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ),
        0 < uvRate → 0 ≤ amplitude → 0 ≤ Cuv →
      ∀ (Ready : ∀ (β : ℝ), β ∈ (F.D.slice β).betaRange → ∀ ξ : ℝ × ℝ,
        ξ ∈ (F.D.slice β).parameterRange → ∀ w : K, LastModeSampledNormalizationMember (E w) → Prop),
      Packet6MovingMarkedSeedOn F.D.slice (max 1 F.D.shapeConstant) K E s
        (fun w => generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights)
        B' MP uvRate amplitude Cuv Ready →
      ∀ (z : ℝ → F.K → (w : K) → DressedSourceParameter ((E w).toFast).s₀.val ((E w).toFast).bStar)
        (Δ : RgBulkScalarFamily (ℝ × ℝ)),
      (∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange, ∀ (ξ : F.K)
        (hξ : ξ.val ∈ (F.D.slice β).parameterRange) (w : K),
        ∃ M : LastModeSampledNormalizationMember (E w), Ready β hβ ξ.val hξ w M ∧
          M.param = z β ξ w ∧
          Δ β ξ.val w.val.toLiquidHoneycombWeights =
            lastMode_sampledBulkScalar M.chart M.interaction M.history B.flow.ρ B.flow.cΓ
              M.ultravioletScalar) →
      ∃ a C rate : ℝ, 0 < a ∧ 0 < C ∧ 0 < rate ∧
        Packet6OneInsertionMovingRgBoundPremiseOnSlopes F K (fun w => (E w).toFast)
          (fun w => generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights)
          z Δ a c ∧
        ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
          ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
            ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange) (w : K)
              (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
              GeneralFamilyMovingWitnessAt F m β hβ ξ hξ T hT w.val.toLiquidHoneycombWeights
                (generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights)
                (E w).toFast a c C rate := by
  obtain ⟨capW, hcapW, κMark, hκMark, hT2⟩ :=
    generalFamilyIndexedMovingWitness_scaled_of_externalInputs F K hK hexistence hparity c hc γ row
      hγ hrow
  obtain ⟨κMax, hκMax, hloc⟩ := packet6MovingMemberNumeratorOn_of_localizedFrameSeedOn_plus
  refine ⟨capW, hcapW, min κMark κMax, lt_min hκMark hκMax, ?_⟩
  intro B hBκ
  obtain ⟨B', hlo, hBκ', hcΓ, hsup, hB'⟩ := hloc (packet6FamilyMaxShape F.D)
    (lt_max_of_lt_left one_pos) B (hBκ.trans (min_le_right _ _))
  refine ⟨B', hlo, hBκ', hcΓ, hsup, ?_⟩
  intro d hd hdcap s E hs1 hγd hscale hchart hsupport Mrow hMrow hrows hSupports hdeg MP uvRate
    amplitude Cuv hRate hAmp hCuv Ready hSeed z Δ hsel
  have hscale' : ∀ w, (E w).toFast.s₀ = s := fun w => Subtype.ext (hscale w)
  obtain ⟨a, C, rate, κMax', ρMax, ha, hκa, hC, hrate, _, _, _, hwit⟩ :=
    hT2 d hd hdcap s (fun w => (E w).toFast) hs1 hγd hchart hscale' hsupport Mrow hMrow hrows m
  have hκs : B'.flow.κ * Real.sqrt s.val ≤ a := by
    rw [hBκ']
    exact (mul_le_mul_of_nonneg_right (hBκ.trans (min_le_left _ _)) (Real.sqrt_nonneg _)).trans hκa
  have hnum := hB' K hK E s hscale hchart
    (fun w => generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights) a c
    hSupports hκs hdeg MP uvRate amplitude Cuv hRate hAmp hCuv Ready hSeed
  exact ⟨a, C, rate, ha, hC, hrate,
    packet6OneInsertionMovingRgBoundPremiseOnSlopes_of_memberNumerator F K E
      (fun w => generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights) B.flow a c
      Ready z Δ hnum hsel, hwit⟩

end

end TiltedIsing.Impl.RG.Weak51

