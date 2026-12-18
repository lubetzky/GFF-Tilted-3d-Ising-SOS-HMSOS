-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneGridLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneFiniteWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordLabelledPolynomial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneBareLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordBareWindowReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordWindowRatio
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldOutputSupport
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneGridReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionCoordinates
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldPullback
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordSectionLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumExpandedCorrectedLimit
import Mathlib.Tactic

/-! # Equality of the signed projected field windows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach Topology

noncomputable local instance uvPlaneImageWindowRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance uvPlaneImageWindowSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- At a fixed original site window, the shell-zero ordered correction
and the signed bare field sum agree for each prescribed relative source
image after the spatial section is exhausted. -/
theorem allWord_windowCorrectionRow_eq_bareImage_of_rootEnvelope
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
    (q : ℕ) (marks : Fin (q+1) → CoefficientRgEdge) (window : Finset HexVertex)
    {κ₀ σ₀ C₁ C₂ : ℝ}
    (hShell : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ₀ σ₀ C₁ C₂)
    (I : Finset (Fin (2*G.modes))) (hI : 2 ≤ I.card) (hEven : Even I.card)
    (u : ℝ) (white : HexCoord → CorrectGramSpace) (black : CorrectGramBlackForm → CorrectGramSpace)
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
    (a c : {x : ℝ // 0 < x}) (U : ℝ≥0∞) (hU : U ≠ ⊤)
    (hOrd : ∀ f (root : Fin (2*f)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q L M K S.member 1 c.val
          (firstTreeWindowSite sites f) i) (firstTreeWindowOutput sites f) a.val root) ≤ U)
    {R : ℝ} (hR : 0 < R) (hSum : ∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites S.member R J)
    (ρ : NNReal) (hρ : 0 < ρ) (E : SourceWord → Raw) :

    let P := sourceFastSetup S.family S.member
    let W' := window.image firstTreePatchVertexEquiv
    let ordinary V := vacuumPlanarOuterOrdinaryWindow Q K L M sites S.member V W'
    let marked V b := movingFirstStepMarkedWindowCoefficient Q K L M sites S.member V b W'
    let J := JetKernel.localize O.shell.p P.s0.val (coefficientRgCompensatingJet P.y)
    let Uwin := vacuumPlanarSpatial_outerWindowRaw ordinary marked J
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let A := movingNativeChart O
    let B := vacuumPlanarCorrectedCoefficientEnvelope gc E
    let UV V := vacuumPlanarSpatialRestrict V (orderedField gc (vacuumPlanarSpatialRestrict V Uwin))
    let grid := physicalKernelGrid G A
    let proj := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 0)
    let Γ := Fin q → rgPeriodLattice T.basis
    let word (γ : Γ) := List.ofFn (vacuumLiftedSourceEdge T marks γ)
    let H (k : ℕ) := Σ owner : Fin (q+1) → Fin (k+1),
      Σ p : VacuumPlanarTuple T marks owner, PhysicalFieldBarePlanarHistory p.val.1 G.modes
    let row (x : Σ k, H k) := physicalFieldBarePlanarCutoffRow D β ξ K.weights G S O marks
      x.2.1 x.2.2.1 x.2.2.2 0 I
    (∀ j x, x ∈ window → firstTreePatternSeries TorusFirstTreesPlanarInput.support
      (fun P => 2 * ∑ c, vacuumPlanarSplitActivity Q K.weights Lbare Mbare black u mBare aBare c P)
      (vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow S.family S.member O j)) x ≠ ⊤) →
    firstBulkSourceMarkedNorm marked a c ρ < ⊤ →
    (∀ w n α x, ‖Uwin w n α x‖ ≤ ‖E w n α x‖) →
    ∀ {κ s₀ Ci Cg Cp ρ₁ : ℝ}
      (G₀ : SourceMergerRowBounds (sourceRGRescaledPairing gc s₀) κ s₀ Ci Cg Cp) (hρ₁ : 0 < ρ₁),
    (∀ (v : Pt) w n a z,
      ‖E (w.map (fun f => (f.1 + selectedPatchFourierCoord v,f.2))) n a (fun j => z j+v)‖ =
        ‖E w n a z‖) →
    (∀ {m : ℕ} (typ : Fin m → Fin 3), Summable (correctionSectorRow E typ κ ρ₁ s₀)) →
    (∀ w k a x, Summable (vacuumPlanarCorrectionRootEnvelope gc E w (k+2) a x)) →
    (∀ k (a : Fin (k+2) → JetLeg),
      Summable (fun u : (Γ × (Fin (k+2) → Pt)) × OrderedFieldRoot =>
        vacuumPlanarCorrectionRootEnvelope gc E (word u.1.1) (k+2) a u.1.2 u.2)) →
    Summable (fun x => ‖row x‖) →
    ∀ γ : Γ, (monomialBasis G.modes).coord I
      (proj (grid.source 0 (orderedField gc Uwin (word γ)))) =
    ∑' k : ℕ, ∑' x : {i : H k // i.2.1.val.2 = γ ∧
      Finset.univ.biUnion (fun v => (i.2.1.val.1 v).support) ⊆ window}, row ⟨k,x.val⟩ := by
  classical
  intro P W' ordinary marked J Uwin gc A B UV grid proj Γ word H row hRootBare hw hdom
    κ s₀ Ci Cg Cp ρ₁ G₀ hρ₁ hE hSector hRoot hEmitMass hAbs γ
  obtain ⟨n,s₀',loc,hsite₀⟩ := vacuumPlanarSpatial_exists_windowSite window
  let site := torusFirstStepModeCoordinates.symm ∘ s₀'
  let s := torusFirstStepModeCoordinates ∘ site
  have hsite (x : HexVertex) (hx : x ∈ window) : s (loc x) = torusFirstStepModeCoordinates x.1 :=
    (torusFirstStepModeCoordinates.apply_symm_apply (s₀' (loc x))).trans (hsite₀ x hx)
  let m (V : Finset Pt) := Fintype.card (JetLeg × V)
  let ix (V : Finset Pt) : Fin (m V) ≃ JetLeg × V := (Fintype.equivFin _).symm
  let cut (V : Finset Pt) := m V + Fintype.card (Fin 2 × V) + G.modes + 2
  choose d hd hIdx using fun V => vacuumPlanarSpatial_exists_compatiblePrefix sites V
  let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => K.covariance.kernel S.member (s u - s v)
  let b V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 0
    (fun (i : Fin n) (x : V) => (Real.sqrt C.scale : ℂ) * K.externalKernel S.member (s i-x.val))
  let w V := vacuumPlanarSpatial_sectionLiftWeights V (ix V) O.shell.p 1
    (fun (i : Fin n) (x : V) => (Real.sqrt C.scale : ℂ)⁻¹ * K.externalKernel S.member (x.val-s i))
  let lift V := firstStepGaussianLinearGeneratorMap (b V) (w V)
  let J₀ V := vacuumPlanarSpatial_windowCompensator P V (ix V)
  let C₀ V := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V)
  let emit V := vacuumPlanarSpatial_gridEmit G O V (ix V)
  let pr := G.projection (physicalNativeShellChart A) 0
  let moment V (X : Algebra n) := finiteVolumeShellMoment (C₀ V) LinearMap.id (pr.comp (emit V))
    (finiteVolumeShellMoment fast LinearMap.id (lift V) X * bilinearExp (m V) (J₀ V))
  let Z γ := allWordPlanarWindowPolynomial D β ξ K.weights (vacuumLiftedSourceEdge T marks γ) window loc
  let f (Y : Algebra G.modes) := finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y)
  let read V (X : Algebra n) := (monomialBasis G.modes).coord I (f (moment V X))
  let bare (γ : Γ) := ∑' k : ℕ, ∑' x : {i : H k // i.2.1.val.2 = γ ∧
    Finset.univ.biUnion (fun v => (i.2.1.val.1 v).support) ⊆ window}, row ⟨k,x.val⟩
  let Csite (j : Fin 2) : Matrix (Fin n) (Fin n) ℂ := fun a b =>
    physicalVacuumNativeLatticeRow S.family S.member O j (s a-s b)
  have hReadBare (γ : Γ) (j : Fin 2) := allWord_bareVacuumWindow_readout_eq_rows_of_rootedActivity
    Q S O j K hfast u white black hGram Lbare Mbare mBare aBare hmBare haBare.le hdet
    (hlocal j) (hmass j) marks haBare γ window s loc hsite (hRootBare j)
  have hBase (γ : Γ) (j : Fin 2) : gaussianCovarianceFunctional (Csite j) (Z γ 0) ≠ 0 :=
    (hReadBare γ j).1
  have hBaseV := (vacuumPlanarSpatial_allWordWindowRatio_tendsto_of_memberReserves D β ξ
    S.family S.member O hO K hF hscale hboundary hsep hprofile hfast M₀ hM₀ hM T q marks
    window s loc m ix hBase).1
  have hC (V : Finset Pt) : (fun i k : Fin (m V) =>
      gc.value ((ix V i).1,(ix V i).2.val) ((ix V k).1,(ix V k).2.val)) = C₀ V := by
    unfold C₀ vacuumPlanarSpatial_sectionCutoffMatrix
    rw [vacuumPlanarSpatial_sectionDiagonal_zero]
  let Uin V := vacuumPlanarSpatialRestrict V Uwin
  have hUin (V : Finset Pt) (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      ‖Uin V w n a x‖ ≤ ‖E w n a x‖ := by
    simp only [Uin, vacuumPlanarSpatialRestrict]
    split
    · exact hdom w n a x
    · rw [norm_zero]
      exact norm_nonneg _
  have hUlim (w : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      Tendsto (fun V => Uin V w n a x) atTop (𝓝 (Uwin w n a x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (Finset.univ.image x)] with V hV
    have hx i := hV (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simp only [Uin, vacuumPlanarSpatialRestrict, ite_eq_left hx]
  have hSection (w : SourceWord) (k : ℕ) (a : Fin (k+2) → JetLeg) (x : Fin (k+2) → Pt) :=
    allWord_correctedInput_tendsto_of_rootEnvelope G₀ hρ₁ Uin Uwin E hE hSector hUin hdom hUlim
      w k a x (hRoot w k a x)
  have hDomV V w k a x : ‖UV V w (k+2) a x‖ ≤ ‖B w (k+2) a x‖ := by
    simp only [UV, vacuumPlanarSpatialRestrict]
    split
    · exact (hSection w k a x).1 V
    · rw [norm_zero]
      exact norm_nonneg _
  have hLimV w k a x :
      Tendsto (fun V => UV V w (k+2) a x) atTop (𝓝 (orderedField gc Uwin w (k+2) a x)) := by
    apply (hSection w k a x).2.congr'
    filter_upwards [eventually_ge_atTop (Finset.univ.image x)] with V hV
    exact (ite_eq_left (fun j => hV (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).symm
  have hEmitAt (k : ℕ) (a : Fin (k+2) → JetLeg) :
      Summable (fun u : (Fin (k+2) → Pt) × OrderedFieldRoot =>
        vacuumPlanarCorrectionRootEnvelope gc E (word γ) (k+2) a u.1 u.2) :=
    (hEmitMass k a).comp_injective
      (i := fun u : (Fin (k+2) → Pt) × OrderedFieldRoot => ((γ,u.1),u.2))
      (fun _ _ h => congrArg (fun u : (Γ × (Fin (k+2) → Pt)) × OrderedFieldRoot =>
        (u.1.2,u.2)) h)
  have hNative : Tendsto
      (fun V => (monomialBasis G.modes).coord I (proj (grid.source 0 (UV V (word γ)))))
      atTop (𝓝 ((monomialBasis G.modes).coord I
        (proj (grid.source 0 (orderedField gc Uwin (word γ)))))) := by
    have h := allWord_gridSource_tendsto_of_coefficientMass grid 0 proj UV
      (orderedField gc Uwin) (fun _ : Unit => word γ) I
      (fun n a u => ‖B (word γ) n a u.2‖) (by
        intro n a hn
        obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
        have h := ((hEmitAt k a).prod).comp_injective
          (i := fun u : Unit × (Fin (k+2) → Pt) => u.2)
          (fun a b h => Prod.ext (Subsingleton.elim a.1 b.1) h)
        apply h.congr
        intro u
        change _ = ‖((∑' i, vacuumPlanarCorrectionRootEnvelope gc E
          (word γ) (k+2) a u.2 i : ℝ) : ℂ)‖
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
          (tsum_nonneg (vacuumPlanarCorrectionRootEnvelope_nonneg gc E (word γ) _ a u.2))]
        rfl) (by
        intro V n a u hn
        obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
        exact hDomV V (word γ) k a u.2) (by
        intro n a u hn
        obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
        exact hLimV (word γ) k a u.2)
    simpa only [tsum_fintype, Fintype.sum_unique] using h
  have hFin : ∀ᶠ V in atTop, AnalyticAt ℂ (f ∘ moment V ∘ Z γ) 0 ∧
      ((q+1).factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ (q+1) (read V ∘ Z γ) 0 (allWordCoordinateDirection (q+1)) =
        (monomialBasis G.modes).coord I (proj (grid.source 0 (UV V (word γ)))) := by
    filter_upwards [hBaseV] with V hNZ
    have hc : Fintype.card (JetLeg × V) ≤ 2*cut V := by dsimp [cut,m]; omega
    have hc₀ : Fintype.card (Fin 2 × V) ≤ 2*cut V := by dsimp [cut]; omega
    have hc₂ : 2 ≤ 2*cut V := by dsimp [cut]; omega
    have hcI : I.card ≤ 2*cut V := by
      have hCard := I.card_le_univ.trans_eq (Fintype.card_fin (2*G.modes))
      -- The readout is stable on spatial sections large enough for the coordinate.
      dsimp [cut,m] at *
      omega
    have hLift := vacuumPlanarSpatial_sectionLift_eq_physical K S.member s sites V (ix V)
      O.shell.p (hIdx V)
    have h := allWord_finiteCorrectionWindow_eq_raw_of_subwordMass Q K S.member heven L M sites
      window (d := d V) loc s hsite V (ix V) (hd V) P gc G A (emit V) (cut V) hc hc₀ hc₂
      a c U hU hOrd hR hSum ρ hρ hw G₀ hρ₁ E hE hSector q (vacuumLiftedSourceEdge T marks γ)
    dsimp only at h
    rw [hLift,hC V] at h
    have hRows := h hdom (fun _ k a x => hRoot _ k a (Subtype.val ∘ x)) (hNZ γ)
    simp only [← field_shellMoment_map_surviving, LinearMap.comp_id] at hRows
    have hPos (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (hx : ¬ ∀ i, x i ∈ V) :
        UV V (word γ) n a x = 0 := by
      simp only [UV, vacuumPlanarSpatialRestrict, hx, ite_false]
    have hCoord := vacuumPlanarSpatial_rawPolynomial_coord_eq_gridSource_zero G O V (ix V) (2*cut V)
      (UV V (word γ)) I hI hEven hcI hPos
    let L := ((monomialBasis G.modes).coord I).toContinuousLinearMap
    have hLeft := congrArg L hRows.2
    rw [map_smul,smul_eq_mul] at hLeft
    have hTaylor := DFunLike.congr_fun (L.iteratedFDeriv_comp_left (i := q+1) (n := ⊤)
      hRows.1.contDiffAt le_top) (allWordCoordinateDirection (q+1))
    exact ⟨hRows.1,(congrArg (((q+1).factorial : ℂ)⁻¹ * ·) hTaylor).trans (hLeft.trans hCoord)⟩
  have hPhys : Tendsto (fun V => ((q+1).factorial : ℂ)⁻¹ *
      iteratedFDeriv ℂ (q+1) (read V ∘ Z γ) 0 (allWordCoordinateDirection (q+1))) atTop
      (𝓝 (bare γ)) := by
    have hLimit := allWord_cutoffZeroFieldReadout_tendsto_bare_of_reserves Q G S O hO K hF hscale
      hboundary hsep hprofile hfast M₀ hM₀ hM hShell m ix marks γ window site loc hsite I (Finset.card_pos.mp (by omega))
      u white black hGram Lbare Mbare mBare aBare hmBare haBare hdet (hlocal 0) (hmass 0)
      (hRootBare 0) (hBase γ 0) hAbs
    refine hLimit.congr' ?_
    filter_upwards [hFin] with V hV
    let L := ((monomialBasis G.modes).coord I).toContinuousLinearMap
    have hd := DFunLike.congr_fun (L.iteratedFDeriv_comp_left (i := q+1) (n := ⊤)
      hV.1.contDiffAt le_top) (allWordCoordinateDirection (q+1))
    exact congrArg (((q+1).factorial : ℂ)⁻¹ * ·) hd.symm
  apply tendsto_nhds_unique hNative
  refine hPhys.congr' ?_
  filter_upwards [hFin] with V hV
  exact hV.2

end TiltedIsing.Impl.RG.Packet3

