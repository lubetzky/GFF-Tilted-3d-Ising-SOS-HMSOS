-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledRealizedMember
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
import TiltedIsing.Impl.Transfer.LastModeMatchedExactZeroSetup

/-! # Physical chart projection for sampled matched membership -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- A physical first step on the selected parameter domain gives a
normalization member on any exact-zero family with the same bare data.
The chart witness may have different quantitative bounds. The fast
chart and the exact-zero chart use the same point, and the compensation
uses the supplied interaction at its actual outer radius. -/
theorem lastMode_realizedSampledMemberAt_of_physicalFastChart
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (L : ℕ+)
    (packing : Dimers.PlaneHoneycombMatching)
    (w : LiquidHoneycombWeights) (MP : CoefficientRgMatchedFlowParameters)
    (E : DressedDispersionSourceExactZeroFamily)
    (hE : E.source.chart = kasteleynFamilyChart w) (hs : E.s₀ = MP.s₀)
    (fast : DressedDispersionSourceFastFamily)
    (hsource : fast.source.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (hfastScale : fast.s₀ = E.s₀)
    (z : DressedSourceParameter fast.s₀.val fast.bStar)
    (y : DressedSourceParameter E.s₀.val E.bStar) (hy : z.val = y.val)
    {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter E.s₀.val E.bStar) C)
    (sites : ℕ ≃ HexCoord) (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    (H : SourceCriticalHistory)
    (hsep : ∀ ν ν', ν ≠ ν' → 2 * MP.r.val < momentumTorusDistance (D.shell.p ν) (D.shell.p ν'))
    (hanchor : anchoredKernelNorm
      (movingFirstStepSignedKernel Q K L packing 1 sites y) MP.a MP.c ≠ ⊤)
    (hV : V = coefficientRgCompensatedInitialInteraction
      (movingFirstStepPhysicalInteraction Q L packing K y sites MP.a MP.c MP.r
        D.shell.p hsep hanchor).toJetKernel (infraredScale D.shell 0) y.val)
    (hchart : S2PhysicalChart fast z D) (hTuned : LastModeSampledTunedHistoryAt D V H MP β) :
    ∃ M : LastModeSampledNormalizationMember E,
      LastModeRealizedSampledMemberAt hβ hξ K MP E.s₀.val sites M ∧
      M.param = y ∧ M.chart = D ∧ M.history = H ∧ HEq M.interaction V := by
  have hbare : fast.source.toDressedDispersionSourceData = E.source.toDressedDispersionSourceData := by
    rw [hsource]
    have sameData (A B : DressedDispersionSourceData) (h : A.chart = B.chart) : A = B := by
      cases A
      cases B
      cases h
      rfl
    exact sameData _ _ hE.symm
  have hsetup := lastMode_sourceFastSetup_eq_exactZero_of_data fast E z y hbare hfastScale hy
  obtain ⟨hscale, hp, hD, _, hA, hχ⟩ := hchart
  have hsD : D.shell.dStar.val = MP.s₀.val :=
    congrArg Subtype.val (hscale.trans (hfastScale.trans hs))
  have hcenters : D.shell.p = movingFirstStepFermiPoints E.toFast y := by
    rw [hp]
    funext ν
    simp only [movingFirstStepFermiPoints, hsetup]
    rfl
  have hD' (k : ℝ × ℝ) : D.shell.D k = physicalDressedDispersion (E.physicalSetup y) k :=
    (hD k).trans (congrArg (fun P => physicalDressedDispersion P k) hsetup)
  have hA' (q : ℝ × ℝ) : D.A q = physicalDispersionCoordinateMap (E.physicalSetup y) q :=
    (hA q).trans (congrArg (fun P => physicalDispersionCoordinateMap P q) hsetup)
  have hχ' (q : ℝ × ℝ) : D.shell.chi q = (E.physicalSetup y).chi q :=
    (hχ q).trans (congrArg (fun P => P.chi q) hsetup)
  have hProfile : D.shell.chi = honeycombShellCutoff := by
    apply funext
    intro q
    have h := hχ' q
    change D.shell.chi q = E.source.chart.chi q at h
    rw [hE] at h
    exact h
  have hV' := hV
  rw [show infraredScale D.shell 0 = MP.s₀.val by simp [infraredScale, hsD]] at hV'
  let Δ := ∑' i, lastMode_movingPlanarVacuumRootTerm Q L packing K y 0 i
  let M := lastMode_sampledNormalizationMemberOfPhysicalChart E y D V H Δ hcenters hD' hA'
  refine ⟨M, ?_, rfl, rfl, rfl, HEq.rfl⟩
  rw [hs]
  exact lastMode_realizedSampledMemberAt_of_compensated Q L packing E K y sites D V H MP
    hcenters hD' hA' hProfile hχ' hsD hsep hanchor hV' hTuned

/-- Transport the sampled member's physical chart to the exact-zero family
selected at its weight. The two witnesses may carry different quantitative
bounds. The physical symbol, centers, coordinate map and cutoff use the
same bare source data and the same moving parameter (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
The sampled action is the supplied interaction and history. -/
theorem lastMode_realizedSampledMemberAt_of_physicalSampledChart
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
    (w : LiquidHoneycombWeights) (MP : CoefficientRgMatchedFlowParameters) (hb : 0 < MP.bStar)
    (Wt Wt₀ : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
    (hs : MP.s₀.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt))
    (hbs : MP.bStar ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt))
    (hs₀ : MP.s₀.val ≤ dressedDispersionFamilyExactZeroScale
      (kasteleynDressedDispersionSourceWith w Wt₀))
    (hbs₀ : MP.bStar ≤ dressedDispersionFamilyExactZeroScale
      (kasteleynDressedDispersionSourceWith w Wt₀))
    {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) C)
    (y : DressedSourceParameter MP.s₀.val MP.bStar) (sites : ℕ ≃ HexCoord)
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (hsep : ∀ ν ν', ν ≠ ν' → 2 * MP.r.val < momentumTorusDistance (D.shell.p ν) (D.shell.p ν'))
    (hanchor : anchoredKernelNorm
      (movingFirstStepSignedKernel Q K L packing 1 sites y) MP.a MP.c ≠ ⊤)
    (hV : V = coefficientRgCompensatedInitialInteraction
      (movingFirstStepPhysicalInteraction Q L packing K y sites MP.a MP.c MP.r
        D.shell.p hsep hanchor).toJetKernel MP.s₀.val y.val) :
    let fast := kasteleynMovingFastFamilyOf w Wt MP.s₀ MP.bStar hb hs hbs
    let E : DressedDispersionSourceExactZeroFamily :=
      ⟨kasteleynDressedDispersionSourceWith w Wt₀, MP.s₀, MP.bStar, hb, hs₀, hbs₀⟩
    S2PhysicalChart fast y D →
    LastModeSampledTunedHistoryAt D V H MP β →
    ∃ M : LastModeSampledNormalizationMember E,
      LastModeRealizedSampledMemberAt hβ hξ K MP MP.s₀.val sites M ∧
      M.param = y ∧ M.chart = D ∧ M.history = H ∧ HEq M.interaction V := by
  intro fast E hchart hTuned
  have hsD : D.shell.dStar.val = MP.s₀.val := congrArg Subtype.val hchart.1
  have hzero : infraredScale D.shell 0 = MP.s₀.val := by simp [infraredScale, hsD]
  exact lastMode_realizedSampledMemberAt_of_physicalFastChart Q L packing w MP E rfl rfl
    fast rfl rfl y y rfl K sites D V H hsep hanchor (hzero.symm ▸ hV) hchart hTuned

end TiltedIsing.Impl.Transfer
