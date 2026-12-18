-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFiniteSelection
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledJointNormalization

/-! # Normalization on the selected finite comparison frame -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter Set

/-- Partition bounds and the scalar identity on a single retained
frame, with the two extra torus cutoffs supplied by its consumer. -/
@[expose] def HmsosCanonicalSampledFramePartitionBounds
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    (B : HmsosCanonicalPhysicalBulkFamily K hK W)
    {d e m : ℝ}
    (F : HmsosSampledNormalizationFirstStep (pressureWeightCoordinates '' W.weights) d e m)
    {ord : LinearOrder FieldOccurrence}
    (hAt : ∀ β hlarge hβ ξ hξ w hw,
      let Q := B.bulk β hlarge hβ ξ hξ w hw
      Q.ord = ord ∧ HmsosCanonicalSampledBulkFrameAt F ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ Q)
    (data : HmsosSampledStoppedNormalizationData) : Prop :=
  ∀ (Nframe : ℕ) (Nsource : ℝ → Finset CoefficientRgEdge → ℕ),
  ∃ (Δ : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights → ℂ) (c C₀ β₁ : ℝ),
    0 < c ∧ 0 < C₀ ∧
    ∀ β (hlarge : B.β₀ ≤ β), β₁ ≤ β →
      ∀ hβ : β ∈ ((FH K hK).slice β).betaRange,
      ∃ N₀ : ℕ,
        let Ncan (E : Finset CoefficientRgEdge) := max (max N₀ Nframe) (Nsource β E)
        ∀ ξ (hξ : ξ ∈ (FH K hK).parameterRange), ∀ w (hw : w ∈ W.weights),
          let Q := B.bulk β hlarge hβ ξ hξ w hw
          let v : pressureWeightCoordinates '' W.weights := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
          let M := (hAt β hlarge hβ ξ hξ w hw).2.choose
          Q.dispersion = rgDressedFourierDispersion ((F.exactZero v).physicalSetup M.param) ∧
          Δ β ξ w = lastMode_sampledBulkScalar M.chart M.interaction M.history data.C.ρ data.C.cΓ
            M.ultravioletScalar ∧
          HmsosSampledStoppedReadoutWithFrameAt hβ
            (coefficientRgMemSliceParameterRange (FH K hK) hξ β) v.val M N₀ data.lo.val data.C
            (coefficientRgMovingScale B.MP.Cd B.MP.cd β) data.Cr data.Cu ∧
          ∀ T (hT : T ∈ ((FH K hK).slice β).tori), Ncan ∅ ≤ (T.scale : ℕ) →
            let normalization := hmsosCanonicalSourceNormalization T Q.dispersion (Δ β ξ w)
            let Z := ∑' P : RGTorusPerfectEdgeMatching T,
              interactingWitnessCanonicalWeight (((FH K hK).slice β).torusCoefficient β ξ T hT) w P
            c * normalization ≤ Z ∧ Z ≤ C₀ * normalization

set_option backward.isDefEq.respectTransparency false in
/-- The retained readout proves both canonical bounds at its own scalar
and dispersion (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem hmsosCanonicalSampledFramePartitionBounds_of_polynomial
    (hparity : HoneycombTorusParitySignInput)
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    (B : HmsosCanonicalPhysicalBulkFamily K hK W)
    {d e m : ℝ}
    (F : HmsosSampledNormalizationFirstStep (pressureWeightCoordinates '' W.weights) d e m)
    {ord : LinearOrder FieldOccurrence}
    (hAt : ∀ β hlarge hβ ξ hξ w hw,
      let Q := B.bulk β hlarge hβ ξ hξ w hw
      Q.ord = ord ∧ HmsosCanonicalSampledBulkFrameAt F ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ Q)
    (data : HmsosSampledStoppedNormalizationData)
    (hPoly : letI := ord
      LastModeSampledStoppedReadoutsWithPolynomialFor ((FH K hK).slice 0) _ F.exactZero data.lo.val
        (fun _ hβ _ hξ v M =>
          LastModeRealizedSampledMemberAt hβ hξ (F.family v) B.MP F.s.val F.sites M)
        data.C (coefficientRgMovingScale B.MP.Cd B.MP.cd) data.Cr data.Cu) :
    HmsosCanonicalSampledFramePartitionBounds B F hAt data := by
  letI : LinearOrder FieldOccurrence := ord
  classical
  have hFrame := hPoly.toFrame
  let C := data.C
  intro Nframe Nsource
  obtain ⟨c, C₀, hc, hC₀, hNorm⟩ := hmsosSampledStoppedNormalizationFor_of_framedReadouts
    K hK (hmsosCanonicalSampledWeights_compact W) F B.MP hparity data.lo.property hFrame
  obtain ⟨β₁, hNorm⟩ := eventually_atTop.1 hNorm
  let Δ (β : ℝ) (ξ : ℝ × ℝ) (w : LiquidHoneycombWeights) : ℂ :=
    if h : B.β₀ ≤ β ∧ β ∈ ((FH K hK).slice β).betaRange ∧
        ξ ∈ (FH K hK).parameterRange ∧ w ∈ W.weights then
      let M := (hAt β h.1 h.2.1 ξ h.2.2.1 w h.2.2.2).2.choose
      lastMode_sampledBulkScalar M.chart M.interaction M.history C.ρ C.cΓ M.ultravioletScalar
    else 0
  refine ⟨Δ, c, C₀, β₁, hc, hC₀, ?_⟩
  intro β hlarge hβ₁ hβ
  let hN := hNorm β hβ₁ hβ
  refine ⟨hN.choose, ?_⟩
  intro Ncan ξ hξ w hw Q v M
  have hOrd : Q.ord = ord := (hAt β hlarge hβ ξ hξ w hw).1
  have hMember := (hAt β hlarge hβ ξ hξ w hw).2.choose_spec
  obtain ⟨_, _, _, hRealized, hChart, _, _, _⟩ := hMember
  let Ready (order : LinearOrder FieldOccurrence) : Prop :=
    letI := order
    LastModeRealizedSampledMemberAt hβ
      (coefficientRgMemSliceParameterRange (FH K hK) hξ β) (F.family v)
      B.MP F.s.val F.sites M
  have hReady : Ready ord := Eq.mp (congrArg Ready hOrd) hRealized
  have hD := hmsosCanonicalSampledDispersion_eq_of_frameChart Q M hChart
  have hΔ : Δ β ξ w =
      lastMode_sampledBulkScalar M.chart M.interaction M.history C.ρ C.cΓ M.ultravioletScalar :=
    dite_eq_left ⟨hlarge, hβ, hξ, hw⟩
  have hData := hN.choose_spec ξ _ v M hReady
  refine ⟨hD, hΔ, hData.1, ?_⟩
  intro T hT hSize normalization Z
  have hSize' : hN.choose ≤ (T.scale : ℕ) :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hSize
  have hBound := hData.2 T hT hSize'
  have hw' : v.val.toLiquidHoneycombWeights = w := by
    cases w
    rfl
  simpa only [normalization, Z, hD, hΔ, hw'] using hBound

set_option backward.isDefEq.respectTransparency false in
/-- The finite certificate and both canonical partition bounds share the
retained first step and frame. The frame supplies the scalar and dispersion
in the normalization, with a common cutoff before slope and weight
(the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem hmsosCanonicalSampledFiniteNormalizationV2_of_externalInputs_and_S2
    (hBrouwer : BrouwerFixedPointInput) (hS2 : S2)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet) :
    let B := hmsosCanonicalSampledFiniteBulkV2_of_externalInputs_and_S2
      hBrouwer hS2 hexistence hparity K hK W
    HmsosCanonicalSampledBulkTaylor B ∧ HmsosCanonicalSampledBulkOneSource B ∧
      HmsosCanonicalSampledBulkDiscControl B ∧ HmsosCanonicalSampledBulkFixedMark B ∧
      ∃ (d e m : ℝ) (F : HmsosSampledNormalizationFirstStep
          (pressureWeightCoordinates '' W.weights) d e m) (ord : LinearOrder FieldOccurrence),
        B.MP.s₀ = F.s ∧ B.MP.bStar = F.b.val ∧
        ∃ (hAt : ∀ β hlarge hβ ξ hξ w hw,
            let Q := B.bulk β hlarge hβ ξ hξ w hw
            Q.ord = ord ∧ HmsosCanonicalSampledBulkFrameAt F ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ Q)
          (data : HmsosSampledStoppedNormalizationData) (uv : HmsosSampledFiniteUVData),
          (letI := ord
           LastModeSampledStoppedReadoutsWithPolynomialFor ((FH K hK).slice 0) _ F.exactZero data.lo.val
             (fun _ hβ _ hξ v M =>
               LastModeRealizedSampledMemberAt hβ hξ (F.family v) B.MP F.s.val F.sites M)
             data.C (coefficientRgMovingScale B.MP.Cd B.MP.cd) data.Cr data.Cu) ∧
          (∀ w ∈ pressureWeightCoordinates '' W.weights,
            data.pressure.val ≤ freeDimerPressure w.toLiquidHoneycombWeights) ∧
          B.MP.c.val * lastMode_ultravioletExteriorCost F.constants * Real.sqrt F.constants.scale ≤
            data.pressure.val / 128 ∧
          2 * data.C.ρ * Real.sqrt F.s.val ≤ B.MP.c.val ∧ B.MP.c.val = 1 ∧
          16 * data.C.κ * Real.sqrt F.s.val ≤ F.constants.rowExponent ∧
          16 * data.C.κ * Real.sqrt F.s.val ≤ F.constants.externalExponent ∧
          384 * data.C.κ ≤ data.pressure.val ∧
          uv.FirstStep F ∧
          (∀ β hlarge hβ ξ hξ w hw,
            let Q := B.bulk β hlarge hβ ξ hξ w hw
            let v : pressureWeightCoordinates '' W.weights :=
              ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
            let frame := (hAt β hlarge hβ ξ hξ w hw).2
            let M := frame.choose
            letI := Q.ord
            HmsosCanonicalSampledBulkNativeSourceAt F v Q frame B.r ∧
            (∃ N₀ : ℕ, LastModeSampledStoppedReadoutWithPolynomialAt hβ
              (coefficientRgMemSliceParameterRange (FH K hK) hξ β) v.val M N₀ data.lo.val data.C
              (coefficientRgMovingScale B.MP.Cd B.MP.cd β) data.Cr data.Cu) ∧
            HmsosSampledNormalizationUVScalarAt hβ
              (coefficientRgMemSliceParameterRange (FH K hK) hξ β) F v Q M
              (fun E => ⟨B.r E, B.r_pos E⟩) data ∧
            (∀ E, B.r E ≤ data.pressure.val / 64) ∧
            HmsosSampledFiniteUVMemberAt F v M) ∧
          ∀ (Nframe : ℕ) (Nsource : ℝ → Finset CoefficientRgEdge → ℕ),
          ∃ (Δ : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights → ℂ) (c C₀ β₁ : ℝ),
            0 < c ∧ 0 < C₀ ∧
            ∀ β (hlarge : B.β₀ ≤ β), β₁ ≤ β →
              ∀ hβ : β ∈ ((FH K hK).slice β).betaRange,
              ∃ N₀ : ℕ,
                let Ncan (E : Finset CoefficientRgEdge) := max (max N₀ Nframe) (Nsource β E)
                ∀ ξ (hξ : ξ ∈ (FH K hK).parameterRange), ∀ w (hw : w ∈ W.weights),
                  let Q := B.bulk β hlarge hβ ξ hξ w hw
                  let v : pressureWeightCoordinates '' W.weights := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
                  let M := (hAt β hlarge hβ ξ hξ w hw).2.choose
                  Q.dispersion = rgDressedFourierDispersion ((F.exactZero v).physicalSetup M.param) ∧
                  Δ β ξ w = lastMode_sampledBulkScalar M.chart M.interaction M.history data.C.ρ data.C.cΓ
                    M.ultravioletScalar ∧
                  HmsosSampledStoppedReadoutWithFrameAt hβ
                    (coefficientRgMemSliceParameterRange (FH K hK) hξ β) v.val M N₀ data.lo.val data.C
                    (coefficientRgMovingScale B.MP.Cd B.MP.cd β) data.Cr data.Cu ∧
                  ∀ T (hT : T ∈ ((FH K hK).slice β).tori), Ncan ∅ ≤ (T.scale : ℕ) →
                    let normalization := hmsosCanonicalSourceNormalization T Q.dispersion (Δ β ξ w)
                    let Z := ∑' P : RGTorusPerfectEdgeMatching T,
                      interactingWitnessCanonicalWeight (((FH K hK).slice β).torusCoefficient β ξ T hT) w P
                    c * normalization ≤ Z ∧ Z ≤ C₀ * normalization := by
  classical
  intro B
  obtain ⟨hT, hOne, hDisc, hFixed, d, e, m, F, ord, hs, hb, hAt,
    data, uv, hPoly, hp, hcost, hd, ha, hr, he, hκ, hu, hP⟩ :=
    hmsosCanonicalSampledFiniteSelectionV2_of_externalInputs_and_S2
      hBrouwer hS2 hexistence hparity K hK W
  refine ⟨hT, hOne, hDisc, hFixed, d, e, m, F, ord, hs, hb, hAt,
    data, uv, hPoly, hp, hcost, hd, ha, hr, he, hκ, hu, hP, ?_⟩
  exact hmsosCanonicalSampledFramePartitionBounds_of_polynomial hparity B F hAt data hPoly

end TiltedIsing.Impl.Transfer
