-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLeafMatchedSector
public import TiltedIsing.Impl.RG.CoefficientRgSourceFunctionalSeries
public import TiltedIsing.Impl.RG.FirstStepFamilyMixed
import TiltedIsing.Impl.RG.CoefficientRgSourceFunctionalUniqueness

/-! # Physical source identification for the HMSOS canonical limit -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Grassmann
open Filter Topology

/-- The signed contribution of a mixed first-step tuple at the moving member
`y`, with the same tuple at zero source subtracted before summation.
The mixed series uses the actual fast covariance and slow external fields
of `Kf` for both the interaction and pure source vertices
(Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; Lemma 5.27 [`lem:moving-first-integration`]; §5.5.1 [`sec:bulk-sources`]). -/
noncomputable def hmsosMovingFirstStepSourceSummand [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {ι : Type} {Cf : FirstStepFamilyConstants}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (S : Finset FieldOccurrence) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput E)) : ℂ := by
  classical
  exact if FirstTreePhysicalSupport S then
    let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    let term (B : CoefficientRgFiniteSource E) :=
      firstStepFamilySourceCombinedLogCoefficient L M Kf y 1 (firstTreeWindowSite sites d)
        (firstSourceFiniteInputMap E)
        (firstSourceCombinedCoefficient Q Kf.weights (fun _ => 1)
          (fun edge => ∑ e : E, if torusFirstStepSourceEdge e.val = edge then B e else 0)
          E (fun e => if h : e ∈ E then B ⟨e, h⟩ else 0) ∘ firstSourceFiniteInputMap E)
        i U
    initialEndpoint_supportSign sites S * (term A - term 0)
  else 0

/-- The physical part of `eq:canonical-source-identification`
(Theorem 5.39 [`thm:canonical-local-limit`]), using `thm:bulk-source-functional` (Theorem 5.34 [`thm:bulk-source-functional`]).
At a canonical weight, an applicable matched member supplies the actual
moving first integration, including its source terms. The first-step
coefficients use the same moving fast covariance and external fields as
the compensated initial interaction. The shells use that member's
normalized shells, prescribed history and initial interaction.
The response is for the canonical law at this same weight, with radii
uniform on the compact set (§5.5.2 [`sec:finite-volume-sources`]). -/
def HmsosCanonicalSourceIdentificationLeaf : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K), K.Nonempty →
    ∀ (W : CoefficientRgCompactLiquidWeightSet) (MP : CoefficientRgMatchedFlowParameters),
      ∃ rE : Finset CoefficientRgEdge → ℝ, (∀ E, 0 < rE E) ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧
        ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ ((FH K hK).slice β).betaRange) →
          ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange),
            let F := (FH K hK).slice β
            let hξβ := coefficientRgMemSliceParameterRange (FH K hK) hξ β
            ∀ w ∈ W.weights,
              ∀ (ord : LinearOrder FieldOccurrence) (D : AdaptedInfraredCutoffData)
                (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ),
                letI := ord
                O.IsMatchedFlowMember MP F β hβ ξ hξβ w →
                ∀ ν : StationaryErgodicLozengeLaw,
                  CoefficientRgCanonicalInfiniteVolumeLaw F hβ hξβ w ν →
                  ∃ (Cf : FirstStepFamilyConstants)
                    (Kf : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) Cf)
                    (hb : 0 < MP.bStar)
                    (V : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
                    (hs : MP.s₀.val ≤ dressedSourceFastScale
                      (kasteleynDressedDispersionSourceWith w V))
                    (hbsmall : MP.bStar ≤ dressedSourceFastScale
                      (kasteleynDressedDispersionSourceWith w V))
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
                    D.shell.dStar.val = MP.s₀.val ∧
                    movingFirstStepFermiPoints fast y = D.shell.p ∧
                    (∀ k, D.shell.D k = physicalDressedDispersion setup k) ∧
                    (∀ q, linearDispersion D.shell 0 q = physicalDispersionLinearPlus setup q) ∧
                    (∀ q, D.A q = physicalDispersionCoordinateMap setup q) ∧
                    (∀ q, D.shell.chi q = setup.chi q) ∧
                    ∃ (hp : ∀ ω ω', ω ≠ ω' →
                      2 * MP.r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'))
                      (R : CoefficientRgBulkSourceResponseData ν)
                      (bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ),
                      (∀ Q : RGCoefficientSplitCertificate F β hβ ξ hξβ,
                        ∃ hnorm : anchoredKernelNorm
                          (movingFirstStepSignedKernel Q Kf L M 1 sites y) MP.a MP.c ≠ ⊤,
                          O.InitialFromCompensated
                            (movingFirstStepPhysicalInteraction Q L M Kf y sites MP.a MP.c MP.r
                              D.shell.p hp hnorm).toJetKernel MP.s₀.val y.val ∧
                          ∀ (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E),
                            ‖A‖ < (R.sourceFunctional E).radius → ∀ S : Finset FieldOccurrence,
                            HasSum (hmsosMovingFirstStepSourceSummand Q Kf L M sites y E A S)
                              (coefficientRgFirstStepSourcePart bulkKernel A S)) ∧
                      ∀ E : Finset CoefficientRgEdge,
                        rE E ≤ (R.sourceFunctional E).radius ∧
                        (R.sourceFunctional E).ultraviolet =
                          coefficientRgFirstStepUltravioletSource bulkKernel E ∧
                        (R.sourceFunctional E).scaleTerm =
                          sourceRGSampledSourceOnlyScaleTerm D O.normalizedShells O.prescribedHistory
                            O.initialInteraction (coefficientRgFirstStepSourceField bulkKernel D.shell.p)

/-- On the response disc the physical series and the canonical response
have the same germ. This uses the UV and shell identities of the physical
identification together with the convergent source series (Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem hmsosCanonicalSourceGerm_of_identifiedTerms
    {ν : StationaryErgodicLozengeLaw} (R : CoefficientRgBulkSourceResponseData ν)
    (E : Finset CoefficientRgEdge) (uv : CoefficientRgFiniteSource E → ℂ)
    (shell : ℕ → CoefficientRgFiniteSource E → ℂ)
    (huv : (R.sourceFunctional E).ultraviolet = uv)
    (hshell : (R.sourceFunctional E).scaleTerm = shell) :
    (R.sourceFunctional E).limit =ᶠ[𝓝 0] coefficientRgSourceSeriesLimit uv shell := by
  filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E)
    (R.sourceFunctional E).radius_pos] with A hA
  rw [Metric.mem_ball, dist_zero_right] at hA
  simpa only [coefficientRgSourceSeriesLimit, huv, hshell] using
    (R.sourceFunctional E).series_eq A hA

/-- The derivative of the identified physical series is the canonical law's
edge cumulant, including repeated edges (Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem hmsosCanonicalCumulant_of_sourceGerm
    {ν : StationaryErgodicLozengeLaw} (R : CoefficientRgBulkSourceResponseData ν)
    {E : Finset CoefficientRgEdge} {f : CoefficientRgFiniteSource E → ℂ}
    (hf : (R.sourceFunctional E).limit =ᶠ[𝓝 0] f)
    {m : ℕ} (hm : 1 ≤ m) (e : Fin m → CoefficientRgEdge) (he : ∀ i, e i ∈ E) :
    Complex.ofReal (coefficientRgEdgeCumulant ν m e) =
      iteratedFDeriv ℂ m f 0 (fun i => Pi.single ⟨e i, he i⟩ (1 : ℂ)) := by
  rw [R.cumulant_eq m hm e, R.coefficient_is_source_derivative E m hm e he]
  rw [(hf.iteratedFDeriv ℂ m).eq_of_nhds]

/-- Two physical series identified with the same canonical law agree as germs
at zero, independently of the matched dispersion (Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem hmsosCanonicalSourceGerm_eq_of_sameLaw
    {ν : StationaryErgodicLozengeLaw} (R S : CoefficientRgBulkSourceResponseData ν)
    {E : Finset CoefficientRgEdge} {f g : CoefficientRgFiniteSource E → ℂ}
    (hf : (R.sourceFunctional E).limit =ᶠ[𝓝 0] f)
    (hg : (S.sourceFunctional E).limit =ᶠ[𝓝 0] g) :
    f =ᶠ[𝓝 0] g := by
  refine hf.symm.trans (Filter.EventuallyEq.trans ?_ hg)
  filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E)
      (R.sourceFunctional E).radius_pos,
    Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E)
      (S.sourceFunctional E).radius_pos] with A hR hS
  rw [Metric.mem_ball, dist_zero_right] at hR hS
  exact R.limit_eq_on_common_disc S E A hR hS

end TiltedIsing.Impl.Transfer

end
