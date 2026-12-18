-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledBulkJointSelection
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFramedNormalization
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledStopAlignment
import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Empty-source normalization at the joint sampled bulk family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge Filter

/-- The physical member and the public bulk point have the same Fourier
dispersion when their charts agree (Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem hmsosCanonicalSampledDispersion_eq_of_frameChart
    {D : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ D.parameterRange} {MP : CoefficientRgMatchedFlowParameters}
    {w : LiquidHoneycombWeights} (Q : HmsosCanonicalPhysicalBulkAt D β hβ ξ hξ MP w)
    {E : DressedDispersionSourceExactZeroFamily} (M : LastModeSampledNormalizationMember E)
    (hChart : M.chart = Q.cutoff) :
    Q.dispersion = rgDressedFourierDispersion (E.physicalSetup M.param) := by
  funext p
  obtain ⟨k, rfl⟩ := rgFourierProjection_surjective p
  exact (Q.dispersion_eq k).trans ((congrArg (fun R : AdaptedInfraredCutoffData =>
    R.shell.D k) hChart).symm.trans (hmsosSampledNormalizationMember_dispersion M k).symm)

set_option backward.isDefEq.respectTransparency false in
/-- On the joint selector's compact first step, transport the framed
partition bounds to the dispersion of the actual bulk point. The scalar
uses the same ultraviolet, quadratic and sampled vacuum contributions as
the shared stop. The size cutoff includes the bounds for the retained datum
and the support-dependent source cutoff (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). At nonempty slope sets the bulk witness is definitionally
`hmsosCanonicalBulkInputWithJointSources_of_externalInputs_and_S2`. -/
theorem hmsosCanonicalJointNormalization_of_framedReadouts
    (hBrouwer : BrouwerFixedPointInput) (hS2 : S2)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (W : CoefficientRgCompactLiquidWeightSet) :
    let B := Classical.choose
      (hmsosCanonicalSampledBulkJoint_of_externalInputs_and_S2 hBrouwer hS2 hexistence hparity K hK W)
    ∃ (cap extExponent extBound : ℝ)
      (F : HmsosSampledNormalizationFirstStep (pressureWeightCoordinates '' W.weights)
        cap extExponent extBound) (ord : LinearOrder FieldOccurrence),
      B.MP.s₀ = F.s ∧ B.MP.bStar = F.b.val ∧
      ∃ (hAt : ∀ β hlarge hβ ξ hξ w hw,
          let Q := B.bulk β hlarge hβ ξ hξ w hw
          Q.ord = ord ∧
            HmsosCanonicalSampledBulkFrameAt F ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ Q),
        letI := ord
        ∀ {lo : ℝ}, 0 < lo → ∀ {C : JetFlowConstants} {Cr Cu : ℝ},
          HmsosSampledStoppedReadoutsWithFrameFor ((FH K hK).slice 0) _ F.exactZero lo
            (fun _ hβ _ hξ v M =>
              LastModeRealizedSampledMemberAt hβ hξ (F.family v) B.MP F.s.val F.sites M)
            C (coefficientRgMovingScale B.MP.Cd B.MP.cd) Cr Cu →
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
                  Δ β ξ w = lastMode_sampledBulkScalar M.chart M.interaction M.history C.ρ C.cΓ
                    M.ultravioletScalar ∧
                  HmsosSampledStoppedReadoutWithFrameAt hβ
                    (coefficientRgMemSliceParameterRange (FH K hK) hξ β) v.val M N₀ lo C
                    (coefficientRgMovingScale B.MP.Cd B.MP.cd β) Cr Cu ∧
                  ∀ T (hT : T ∈ ((FH K hK).slice β).tori), Ncan ∅ ≤ (T.scale : ℕ) →
                    let normalization := hmsosCanonicalSourceNormalization T Q.dispersion (Δ β ξ w)
                    let Z := ∑' P : RGTorusPerfectEdgeMatching T,
                      interactingWitnessCanonicalWeight (((FH K hK).slice β).torusCoefficient β ξ T hT) w P
                    c * normalization ≤ Z ∧ Z ≤ C₀ * normalization := by
  classical
  intro B
  obtain ⟨cap, extExponent, extBound, F, ord, hs, hb, hAt⟩ :=
    (Classical.choose_spec
      (hmsosCanonicalSampledBulkJoint_of_externalInputs_and_S2
        hBrouwer hS2 hexistence hparity K hK W)).2.2.1
  refine ⟨cap, extExponent, extBound, F, ord, hs, hb, hAt, ?_⟩
  letI := ord
  intro lo hlo C Cr Cu hFrame Nframe Nsource
  obtain ⟨c, C₀, hc, hC₀, hNorm⟩ := hmsosSampledStoppedNormalizationFor_of_framedReadouts
    K hK (hmsosCanonicalSampledWeights_compact W) F B.MP hparity hlo hFrame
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

end TiltedIsing.Impl.Transfer

end
