-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawBulkResponse
public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSourceIdentification

/-! # Physical bulk and finite-volume inputs to the HMSOS law leaf -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann

/-- Bulk source data at a physical matched member (Theorem 5.34 [`thm:bulk-source-functional`]).
The ultraviolet term is the vacuum part of the moving first integration.
The infrared terms use the normalized shells and prescribed history of
the same member. The analytic response has no probability-law field. -/
structure HmsosCanonicalPhysicalBulkAt
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ F.parameterRange)
    (MP : CoefficientRgMatchedFlowParameters) (w : LiquidHoneycombWeights) where
  response : HmsosCanonicalAnalyticBulkResponse
  cutoff : AdaptedInfraredCutoffData
  matched : CoefficientRgMatchedBulkFlowOutput cutoff MP.κ MP.ρ
  ord : LinearOrder FieldOccurrence
  member : letI := ord; matched.IsMatchedFlowMember MP F β hβ ξ hξ w
  dispersion : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ
  dispersion_eq : ∀ k : ℝ × ℝ, dispersion (k.1, k.2) = cutoff.shell.D k
  kernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ
  physical : letI := ord
    ∃ (Cf : FirstStepFamilyConstants)
      (Kf : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) Cf)
      (hb : 0 < MP.bStar)
      (V : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
      (hs : MP.s₀.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w V))
      (hbsmall : MP.bStar ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w V))
      (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
      (y : DressedSourceParameter MP.s₀.val MP.bStar),
      let fast := kasteleynMovingFastFamilyOf w V MP.s₀ MP.bStar hb hs hbsmall
      let setup := sourceFastSetup fast y
      1 ≤ MP.c.val ∧
      Cf.scale = firstStepFamilyMovingSupportConstant
        (kasteleynDressedDispersionSourceWith w V) * MP.s₀.val ∧
      firstStepFamilyExternalCostConstant Cf (2 * Real.exp 1 * MP.c.val) *
        Real.sqrt Cf.scale ≤ freeDimerPressure w / 32 ∧
      Kf.weights = w ∧
      (∀ y' x, Kf.covariance.kernel y' x = dressedSourceFastSpatialMatrixElement fast y' x) ∧
      (∀ y' k, Kf.externalMultiplier y' k =
        firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2 * Cf.scale) k) ∧
      cutoff.shell.dStar.val = MP.s₀.val ∧
      movingFirstStepFermiPoints fast y = cutoff.shell.p ∧
      (∀ k, cutoff.shell.D k = physicalDressedDispersion setup k) ∧
      (∀ q, linearDispersion cutoff.shell 0 q = physicalDispersionLinearPlus setup q) ∧
      (∀ q, cutoff.A q = physicalDispersionCoordinateMap setup q) ∧
      (∀ q, cutoff.shell.chi q = setup.chi q) ∧
      ∃ hp : ∀ ω ω', ω ≠ ω' →
        2 * MP.r.val < momentumTorusDistance (cutoff.shell.p ω) (cutoff.shell.p ω'),
        ∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξ,
          ∃ hnorm : anchoredKernelNorm (movingFirstStepSignedKernel Q Kf L M 1 sites y)
            MP.a MP.c ≠ ⊤,
            matched.InitialFromCompensated
              (movingFirstStepPhysicalInteraction Q L M Kf y sites MP.a MP.c MP.r
                cutoff.shell.p hp hnorm).toJetKernel MP.s₀.val y.val ∧
            ∀ (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E),
              ‖A‖ < (response.sourceFunctional E).radius → ∀ S : Finset FieldOccurrence,
              HasSum (hmsosMovingFirstStepSourceSummand Q Kf L M sites y E A S)
                (coefficientRgFirstStepSourcePart kernel A S)
  ultraviolet_eq (E : Finset CoefficientRgEdge) :
    letI := ord
    (response.sourceFunctional E).ultraviolet = coefficientRgFirstStepUltravioletSource kernel E
  shell_eq (E : Finset CoefficientRgEdge) :
    letI := ord
    (response.sourceFunctional E).scaleTerm =
      sourceRGSourceOnlyScaleTerm cutoff matched.normalizedShells matched.prescribedHistory
        matched.initialInteraction (F := E) (coefficientRgFirstStepSourceField kernel cutoff.shell.p)

/-- Input (a), at fixed compact slopes and liquid weights. All response
constants, source radii and matched-flow parameters precede inverse
temperature (Theorem 5.34 [`thm:bulk-source-functional`]; §5.5.2 [`sec:finite-volume-sources`]). -/
structure HmsosCanonicalPhysicalBulkFamily
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet) where
  MP : CoefficientRgMatchedFlowParameters
  Cr : ℝ
  s₀ : ℝ
  Cr_pos : 0 < Cr
  s₀_pos : 0 < s₀
  r : Finset CoefficientRgEdge → ℝ
  r_pos : ∀ E, 0 < r E
  β₀ : ℝ
  β₀_pos : 0 < β₀
  bulk : ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
    ∀ ξ (hξ : ξ ∈ (FH K hK).parameterRange), ∀ w ∈ W.weights,
      HmsosCanonicalPhysicalBulkAt ((FH K hK).slice β) β hβ ξ
        (coefficientRgMemSliceParameterRange (FH K hK) hξ β) MP w
  uniform : ∀ β hlarge hβ ξ hξ w hw,
    let B := (bulk β hlarge hβ ξ hξ w hw).response
    B.C ≤ Cr ∧ s₀ ≤ B.s₀ ∧ ∀ E, r E ≤ (B.sourceFunctional E).radius

/-- Input (b), the unnormalized comparison for all unit twists, with the
positive empty-source normalization at the very same dispersion and
bulk scalar. Each size cutoff precedes the weights, torus and source
amplitude, and the twisted comparison uses the maximum of the two size
cutoffs (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
@[expose] def HmsosCanonicalTwistedComparisonInput
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    (B : HmsosCanonicalPhysicalBulkFamily K hK W) : Prop :=
  ∃ (Δ : ℝ → (ℝ × ℝ) → LiquidHoneycombWeights → ℂ)
    (c C₀ : ℝ) (C : Finset CoefficientRgEdge → ℝ) (β₁ : ℝ),
    0 < c ∧ 0 < C₀ ∧ (∀ E, 0 < C E) ∧
    ∀ (β : ℝ) (hlarge : B.β₀ ≤ β), β₁ ≤ β →
      (hβ : β ∈ ((FH K hK).slice β).betaRange) →
      ∃ Ncan : Finset CoefficientRgEdge → ℕ,
        ∀ ξ (hξ : ξ ∈ (FH K hK).parameterRange), ∀ w (hw : w ∈ W.weights),
          let F := (FH K hK).slice β
          let hξ' := coefficientRgMemSliceParameterRange (FH K hK) hξ β
          let Q := B.bulk β hlarge hβ ξ hξ w hw
          let normalization (T : RGTorusShape) :=
            hmsosCanonicalSourceNormalization T Q.dispersion (Δ β ξ w)
          (∀ T (hT : T ∈ F.tori), Ncan ∅ ≤ (T.scale : ℕ) →
            let Z := ∑' M : RGTorusPerfectEdgeMatching T,
              interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w M
            c * normalization T ≤ Z ∧ Z ≤ C₀ * normalization T) ∧
          ∀ (E : Finset CoefficientRgEdge) T (hT : T ∈ F.tori),
            max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
            ∀ (A : CoefficientRgFiniteSource E), ‖A‖ ≤ B.r E →
            ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), (∀ i, ‖y i‖ = 1) →
              ‖rgBerezin F β hβ ξ hξ' T hT w y hy (torusFirstStepProjectSources T E A) -
                Complex.exp ((Q.response.sourceFunctional E).limit A) *
                  rgBerezin F β hβ ξ hξ' T hT w y hy (fun _ => 0)‖ ≤
                C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) * normalization T

end TiltedIsing.Impl.Transfer

end
