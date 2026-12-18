-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneImageOuterExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneWindowImage
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedWindowInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterWindowInputs
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumExpandedNativeSelected
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordRawSector

/-! # Exhaust the signed shell-zero correction on the selected outer input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal Topology

/-- The selected activities give the actual compensated input
limit and dominate every primitive window by one absolute envelope.
The signed bare expansion then holds for the original ordered correction
at every positive even exterior coordinate and prescribed relative source image. -/
theorem physicalT3_uvBulkSource_eq_bareImage_of_selectedMasses
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist)
    {C : FirstStepFamilyConstants} (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C)
    (hF : S.family.source.chart = kasteleynFamilyChart K.weights)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ C.scale)
    (hboundary : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hsep : 6 * C.scale < ‖liquidRootPlus K.weights - liquidRootMinus K.weights‖)
    (hprofile : ∀ k, K.externalMultiplier S.member k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (hfast : ∀ x, K.covariance.kernel S.member x = dressedSourceFastSpatialMatrixElement S.family S.member x)
    (heven : ∀ x, K.externalKernel S.member (-x) = K.externalKernel S.member x)
    (M₀ : ℝ) (hM₀ : 0 ≤ M₀) (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M₀)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {m : ℕ} (marks : Fin (m+1) → CoefficientRgEdge)
    (I : Finset (Fin (2*G.modes))) (hI : 2 ≤ I.card) (hEven : Even I.card)
    {κ s Ci Cg Cp : ℝ}
    (hShell : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Ci Cg)
    (ctl : SourceMergerRowBounds (sourceRGRescaledPairing
      (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) s) κ s Ci Cg Cp)
    {u : ℝ} (white : HexCoord → CorrectGramSpace) (black : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights S.member (3*C.ordinaryMass) u white black)
    (Lbare : ℕ+) (Mbare : Dimers.PlaneHoneycombMatching) (mBare aBare : ℝ)
    (hmBare : 0 ≤ mBare) (haBare : 0 < aBare)
    (hdet : ∀ P c, vacuumPlanarSplitCoefficient Q K.weights c P ≠ 0 →
      (selectedPatchMatrix (vacuumPlanarInputPatch Lbare Mbare c P).2.2 K.weights).det ≠ 0)
    (hlocal : ∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w)
      (volume.prod volume))
    (hmass : ∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup S.family S.member) O j w q‖
        ∂(volume.prod volume)) ≤ mBare)
    (hRootBare : ∀ j x, firstTreePatternSeries TorusFirstTreesPlanarInput.support
      (fun P => 2 * ∑ c, vacuumPlanarSplitActivity Q K.weights Lbare Mbare black u mBare aBare c P)
      (vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j)) x ≠ ⊤)
    (a c : {x : ℝ // 0 < x}) {ρ : ℝ} (hρ : 0 < ρ)
    {ρm : NNReal} (hρm : 0 < ρm) {B : ℝ≥0∞} (hB : B < ⊤)
    {R dOrd δ : ℝ} (hR : 0 < R)
    (hAct : VacuumPlanarSelectedActivitiesAt Q K L M sites S.member O a c κ ρ ρm B R dOrd δ T (marks 0))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L M 1 sites S.member) a c ≠ ⊤)
    (hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites S.member) a c ≠ ⊤)
    (hs : s = infraredScale O.shell 0) (hs₁ : s ≤ 1)
    (hSpatial : κ * Real.sqrt s ≤ a.val) (hDegree : 2 * ρ * Real.sqrt s / min 1 c.val < 1) :
    let hp := physicalT2_nativeSeparated O
    let V := (movingFirstStepPhysicalInteraction Q L M K S.member sites a c
      (movingNativeScale O.shell.dStar) O.shell.p hp hK).toJetKernel
    let Vabs := (vacuumPlanarOuterOrdinaryInteraction Q K L M sites S.member a c
      (movingNativeScale O.shell.dStar) O.shell.p hp hE).toJetKernel
    let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet S.member.val)
    let E : SourceWord → Raw := fun w => match w with
      | [] => (vacuumPlanarCompensatedEnvelope Vabs J).value
      | f :: fs => firstStepOrderedSourceEndpoint
          (vacuumPlanarOuterMarkedEnvelope Q K L M sites S.member) O.shell.p (f,fs)
    let U : SourceWord → Raw := fun w => match w with
      | [] => (coefficientRgCompensatedInitialInteraction V O.shell.dStar.val S.member.val).value
      | f :: fs => firstStepOrderedSourceEndpoint
          (movingFirstStepBulkKernel Q K L M sites S.member) O.shell.p (f,fs)
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let A := movingNativeChart O
    let proj := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 0)
    let Γ := Fin m → rgPeriodLattice T.basis
    let word (γ : Γ) := List.ofFn (vacuumLiftedSourceEdge T marks γ)
    let H (k : ℕ) := Σ owner : Fin (m+1) → Fin (k+1),
      Σ p : VacuumPlanarTuple T marks owner, PhysicalFieldBarePlanarHistory p.val.1 G.modes
    let row (x : Σ k, H k) := physicalFieldBarePlanarCutoffRow D β ξ K.weights G S O marks
      x.2.1 x.2.2.1 x.2.2.2 0 I
    (∀ w k α x, Summable (vacuumPlanarCorrectionRootEnvelope gc E w (k+2) α x)) →
    (∀ k (α : Fin (k+2) → JetLeg),
      Summable (fun u : (Γ × (Fin (k+2) → Pt)) × OrderedFieldRoot =>
        vacuumPlanarCorrectionRootEnvelope gc E (word u.1.1) (k+2) α u.1.2 u.2)) →
    Summable (fun x => ‖row x‖) →
    ∀ γ : Γ, (monomialBasis G.modes).coord I
      (proj ((physicalKernelGrid G A).source 0 (physicalNativeUVBulkSource O U (word γ)))) =
      ∑' k : ℕ, ∑' x : {x : H k // x.2.1.val.2 = γ}, row ⟨k,x.val⟩ := by
  intro hp V Vabs J E U gc A proj Γ word H row hRoots hImageRoots hAbs γ
  obtain ⟨_, _, _, hData⟩ := vacuumPlanar_rawWindowInputs_of_selectedActivities Q K L M sites
    S.member O a c κ ρ ρm B R dOrd δ T (marks 0) hρm hB hR hAct
  obtain ⟨hLim, hDom, _, _⟩ := hData
  obtain ⟨hOrd, hMark, hSum, _, _, _, hInput, _, _⟩ := hAct
  let marked (W : Finset HexVertex) S₀ b :=
    movingFirstStepMarkedWindowCoefficient Q K L M sites S.member S₀ b
      (W.image firstTreePatchVertexEquiv)
  let win (W : Finset HexVertex) := vacuumPlanarSpatial_outerWindowRaw
    (fun S₀ => vacuumPlanarOuterOrdinaryWindow Q K L M sites S.member S₀
      (W.image firstTreePatchVertexEquiv)) (marked W) J
  have hWin W w n α x : ‖win W w n α x‖ ≤ ‖E w n α x‖ :=
    hDom (W.image firstTreePatchVertexEquiv) w n α x
  have hWinLim w n α x : Tendsto (fun W => win W w n α x) atTop (𝓝 (U w n α x)) :=
    (hLim w n α x).comp (tendsto_finset_image_atTop_atTop firstTreePatchVertexEquiv.apply_symm_apply)
  obtain ⟨hMarkedMass, hMarkedWindow⟩ :=
    vacuumPlanarOuterMarkedEnvelope_bounds_of_absoluteSeries Q K L M sites S.member a c ρm hρm hB.ne hMark
  have hTrans := vacuumPlanar_absoluteOuterInput_norm_translate O
    (vacuumPlanarCompensatedEnvelope Vabs J)
    (vacuumPlanarOuterMarkedEnvelope Q K L M sites S.member)
    (vacuumPlanarOuterMarkedEnvelope_translate Q K L M sites S.member)
    a c ρm hρm (hMarkedMass.trans_lt hB)
  have hScale : s = O.shell.dStar.val := hs.trans (by simp [infraredScale])
  have hFinite : (vacuumPlanarCompensatedEnvelope Vabs J).FiniteAt κ ρ s := by
    rw [hScale]
    exact hInput.trans_lt ENNReal.ofReal_lt_top
  have hSector {q : ℕ} (typ : Fin q → Fin 3) : Summable (correctionSectorRow E typ κ ρ s) := by
    subst s
    exact allWord_outerSector_summable_of_outerCaps O (vacuumPlanarCompensatedEnvelope Vabs J)
      (vacuumPlanarOuterMarkedEnvelope Q K L M sites S.member)
      a c ρm hρm B hB hMarkedMass ctl.kappa_nonneg hρ hs₁ hSpatial hFinite hDegree typ
  have hJ : JetKernel.localize O.shell.p (sourceFastSetup S.family S.member).s0.val
      (coefficientRgCompensatingJet (sourceFastSetup S.family S.member).y) = J :=
    congrArg (fun scale => JetKernel.localize O.shell.p scale (coefficientRgCompensatingJet S.member.val))
      (congrArg Subtype.val hO.1).symm
  have hAtImage (k : ℕ) (α : Fin (k+2) → JetLeg) :
      Summable (fun u : (Fin (k+2) → Pt) × OrderedFieldRoot =>
        vacuumPlanarCorrectionRootEnvelope gc E (word γ) (k+2) α u.1 u.2) :=
    (hImageRoots k α).comp_injective
      (i := fun u : (Fin (k+2) → Pt) × OrderedFieldRoot => ((γ,u.1),u.2))
      (fun _ _ h => congrArg (fun u : (Γ × (Fin (k+2) → Pt)) × OrderedFieldRoot =>
        (u.1.2,u.2)) h)
  apply allWord_gridUVCorrection_eq_bareImage_of_windowComparison D β ξ K.weights G S O marks I
    γ win U E ctl hρ hTrans hSector hWin hWinLim hAtImage hAbs
  refine Eventually.of_forall fun W => ?_
  have hMarkWin : firstBulkSourceMarkedNorm (marked W) a c ρm < ⊤ :=
    ((vacuumPlanar_markedNorm_mono_of_norm_le _ _ a c ρm
      (fun S₀ b => hMarkedWindow S₀ b (W.image firstTreePatchVertexEquiv))).trans hMarkedMass).trans_lt hB
  have hRows := allWord_windowCorrectionRow_eq_bareImage_of_rootEnvelope Q G S O hO K hF hscale
    hboundary hsep hprofile hfast heven M₀ hM₀ hM L M sites m marks W hShell I hI hEven
    u white black hGram Lbare Mbare mBare aBare hmBare haBare hdet hlocal hmass
    a c (ENNReal.ofReal dOrd) ENNReal.ofReal_ne_top hOrd hR hSum ρm hρm E
  simp only [hJ] at hRows
  refine (hRows (fun j x _ => hRootBare j x) hMarkWin (hWin W) ctl hρ
    hTrans hSector hRoots hImageRoots hAbs γ).trans ?_
  apply tsum_congr
  intro k
  let hImage (x : H k) := x.2.1.val.2 = γ
  let fits (x : H k) := Finset.univ.biUnion (fun v => (x.2.1.val.1 v).support) ⊆ W
  exact ((Equiv.subtypeSubtypeEquivSubtypeInter hImage fits).tsum_eq
    (fun x => row ⟨k,x.val⟩)).symm

end TiltedIsing.Impl.RG.Packet3
