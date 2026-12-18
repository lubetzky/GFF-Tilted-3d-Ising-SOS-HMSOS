-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionAbsorbedImagesMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarPrimitiveExit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionPrincipalImages

/-! # The planar primitive exit as a difference of two readback rows

On the physical window, the `exit` of the finite-section comparison
(tuples with an omitted owner) tested over the receiving images equals the readback row of the
children masked to the kept patterns minus the readback row of the children masked to all window
inputs of the patch. Both rows are instances of
`physicalT3_masked_uvPlanarTaggedSection_imageRow_eq_absorbed_of_memberReserves`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge PowerSeries Transfer Weak51
open scoped Classical ENNReal Matrix FirstSourceGaussianBanach

local instance uvPlaneExitRowBridgeOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- A positive-degree ordered receiving test ignores the scalar
projection of the absorbed logarithm. -/
theorem uvPlaneExitRowBridge_test_positivePart {m d : ℕ} {V : Finset Pt}
    (ix : Fin m ≃ JetLeg × V) (word : Fin (d+2) → JetLeg × V) (Y : Algebra m) :
    let test := (uvFieldSectionCoefficientTest word).comp
      (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))).toLinearMap
    test (vacuumPlanarSpatial_positivePart m Y) = test Y := by
  intro test
  have hOne : uvFieldSectionCoefficientTest word 1 = 0 := by
    rw [← ExteriorAlgebra.ιMulti_zero_apply (fun j : Fin 0 => j.elim0)]
    exact uvFieldSectionCoefficientTest_otherDegree word (by omega) _
  change test (vacuumPlanarSpatial_positivePart m Y) = test Y
  simp only [vacuumPlanarSpatial_positivePart, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, map_sub, map_smul]
  have hTestOne : test 1 = 0 := by
    simpa only [test, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one] using hOne
  rw [hTestOne, smul_zero, sub_zero]

/-- The sum over the matched primitive mask, as a sum over the filtered window. -/
theorem uvPlaneExitRowBridge_sum_keep_subtype {A : Type*} [AddCommMonoid A]
    (S : Finset TorusFirstTreesPlanarInput) (keep : TorusFirstTreesPlanarInput → Prop)
    [DecidablePred keep] (f : TorusFirstTreesPlanarInput → A) :
    (∑ p : {p : ↥S // keep p.val}, f p.val.val) = ∑ w ∈ S.filter keep, f w := by
  classical
  refine Finset.sum_bij (fun p _ => p.val.val) ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_filter.mpr ⟨p.val.property, p.property⟩
  · intro p _ q _ h
    exact Subtype.ext (Subtype.ext h)
  · intro w hw
    obtain ⟨hwS, hwk⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨⟨w, hwS⟩, hwk⟩, Finset.mem_univ _, rfl⟩
  · intro p _
    rfl

/-- The tested planar exit is the kept-masked readback row minus the all-inputs readback row. -/
theorem physicalT3_uvPlaneExit_eq_maskedRow_sub_row
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
    (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x}) (Bmass : ℝ≥0∞) (hBmass : Bmass ≠ ⊤)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' t : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q P.packingSize (P.packing i) (P.K i) y
            (fun _ => 1) c.val (firstTreeWindowSite sites n) t)
          (firstTreeWindowOutput sites n) a.val root) ≤ Bmass)
    (E : JetKernel (P.O i y).shell.p)
    (hEnv : ∀ n (γ : Fin n → JetLeg) (z : Fin n → Pt),
      ‖E.value n γ z‖ =
        ‖coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
          (vacuumPlanarOuterOrdinaryEnvelope Q (P.K i) P.packingSize (P.packing i) sites y)
          (P.O i y).shell.p) n γ z‖)
    {κ ρ Ci Cg Cp : ℝ} (hρ : 0 < ρ)
    (patch : Finset HexVertex) (keep : TorusFirstTreesPlanarInput → Prop) [DecidablePred keep]
    {n d : ℕ}
    (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    (V : Finset Pt) {m degree : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hd : ∀ v : V, sites.symm (-v.val) < d)
    (hV : ∀ v : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V v ∈ firstTreeWindowSupport sites d)
    (cut : ℕ) (hcut₂ : 2 ≤ 2*cut) (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (he : Even (degree+2)) (hDegree : degree+2 ≤ 2*cut)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (α : Fin (degree+2) → JetLeg)
    (q : Fin (degree+1) → Pt ⧸ torusFirstStepModePeriodLattice T) :
    let O := P.O i y
    let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast i) y) V ix
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let A := 1 + J.transpose * C
    let K := C * A⁻¹
    let R := firstStepGaussianLinearGeneratorMap
      ((1 + C * J.transpose)⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      (A.transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let fast : Matrix (Fin n) (Fin n) ℂ := fun u v => (P.K i).covariance.kernel y (x u - x v)
    let B := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 0
      (fun u v => (Real.sqrt P.C.scale : ℂ) * (P.K i).externalKernel y (x u - v.val))
    let W := vacuumPlanarSpatial_sectionLiftWeights V ix O.shell.p 1
      (fun u v => (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K i).externalKernel y (v.val - x u))
    let L := firstStepGaussianLinearGeneratorMap B W
    let X := ∑ w ∈ vacuumPlanarWindowInputs patch,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ (P.K i).weights e 0) w
    let Zs := (vacuumPlanarWindowInputs patch).filter keep
    let XZ := ∑ w ∈ Zs,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ (P.K i).weights e 0) w
    let site := fast + Matrix.of (fun u v => ∑ a, ∑ b, B u a * K a b * W v b)
    let absorbed := (externalCovarianceFunctional site).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (R.comp L))).toLinearMap
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let r := infraredScale O.shell 0
    let envelope := vacuumPlanarCompensatedEnvelope E
      (JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val))
    let K₀ := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
      (uvPlanarFitsIn (vacuumPlanarWindowInputs patch))
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀ j) []
    let K₀Z := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
      (uvPlanarFitsIn Zs)
    let UZ (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀Z j) []
    let D₀ := physicalNativeShellChart (movingNativeChart O)
    let Γ := torusFirstStepModePeriodLattice T
    let pos (u : Fin (degree+1) → Γ) : Fin (degree+2) → Pt :=
      Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ _ (q,u))
    let Image := {u // ∀ j, pos u j ∈ V}
    let : Finite Image := uvFieldPlanarSectionImages_finite Γ q V
    let : Fintype Image := Fintype.ofFinite Image
    let phase (u : Image) := ∏ j,
      finiteVolumeBBFGridRowPhase Γ (G.flavorTwist D₀) (α j.succ).1 (u.val j)
    let word (u : Image) (j : Fin (degree+2)) : JetLeg × V :=
      (α j, ⟨pos u.val j, u.property j⟩)
    let test (u : Image) := (uvFieldSectionCoefficientTest (word u)).comp
      (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))).toLinearMap
    ∀ M : ℝ, VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) O M →
    ∀ (k : ℕ),
    JetKernelTreeShellControl g κ r Ci Cg →
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) →
    κ * Real.sqrt r ≤ a.val → r ≤ 1 →
    envelope.FiniteAt κ ρ r →
    1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    (Ci / Cg) * (envelope.normAt κ ρ r).toReal / 2 < 1 →
    let mapIn := ExteriorAlgebra.map (LinearMap.id.prod (R.comp L))
    let I := ↥(vacuumPlanarWindowInputs patch)
    let Y (p : I) := vacuumPlanarWindowInput loc
      (vacuumPlanarWindowAmplitude D β ξ (P.K i).weights e 0) p.val
    let exit := -(∑ p ∈ Finset.univ.filter (fun p : Fin (k+1) → I => ¬ ∀ v, keep (p v).val),
      (((k+1).factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant site (fun v => mapIn (Y (p v))))
    ∑ u : Image, phase u * test u exit =
      uvFieldPlanarTaggedImageRow G D₀ g UZ (k+1) ⟨degree, α, q⟩ -
        uvFieldPlanarTaggedImageRow G D₀ g U (k+1) ⟨degree, α, q⟩ := by
  intro O J C A K R fast B W L X Zs XZ site absorbed g r envelope K₀ U K₀Z UZ D₀ Γ pos Image
    hFinite hFintype phase word test M hM k control hpoint hSpace hScale hFiniteEnvelope hUnary
    hReserve hSmall mapIn I Y exit
  have hZs : ∀ a ∈ Zs, a.support ⊆ patch := fun a ha =>
    (mem_vacuumPlanarWindowInputs patch a).mp (Finset.mem_filter.mp ha).1
  have hI := physicalT3_masked_uvPlanarTaggedSection_imageRow_eq_absorbed_of_memberReserves
    Q P i y e sites a c Bmass hBmass hbound E hEnv hρ patch (vacuumPlanarWindowInputs patch)
    (fun a ha => (mem_vacuumPlanarWindowInputs patch a).mp ha) loc x hsite V ix hd hV cut hcut₂
    hcut he hDegree G α q M hM (k+1) (Nat.succ_ne_zero k) control hpoint hSpace hScale
    hFiniteEnvelope hUnary hReserve hSmall
  have hZ := physicalT3_masked_uvPlanarTaggedSection_imageRow_eq_absorbed_of_memberReserves
    Q P i y e sites a c Bmass hBmass hbound E hEnv hρ patch Zs hZs loc x hsite V ix hd hV cut
    hcut₂ hcut he hDegree G α q M hM (k+1) (Nat.succ_ne_zero k) control hpoint hSpace hScale
    hFiniteEnvelope hUnary hReserve hSmall
  have e1 : uvFieldPlanarTaggedImageRow G D₀ g U (k+1) ⟨degree, α, q⟩ =
      ∑ u : Image, phase u * test u (vacuumPlanarSpatial_positivePart m
        (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed X)
          (k+1))) := hI
  have e2 : uvFieldPlanarTaggedImageRow G D₀ g UZ (k+1) ⟨degree, α, q⟩ =
      ∑ u : Image, phase u * test u (vacuumPlanarSpatial_positivePart m
        (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed XZ)
          (k+1))) := hZ
  have hlog := physicalT3_uvPlanarPrimitiveMask_log_sub_eq_exit D β ξ (P.K i).weights e patch
    keep loc site (R.comp L) (k+1)
  have hX : ∑ p : I, Y p = X := by
    simp only [Y, X]
    exact Finset.sum_coe_sort (vacuumPlanarWindowInputs patch) (fun w =>
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ (P.K i).weights e 0) w)
  have hXZ : ∑ p : {p : I // keep p.val}, Y p.val = XZ := by
    simp only [Y, XZ, Zs]
    exact uvPlaneExitRowBridge_sum_keep_subtype (vacuumPlanarWindowInputs patch) keep
      (fun w => vacuumPlanarWindowInput loc
        (vacuumPlanarWindowAmplitude D β ξ (P.K i).weights e 0) w)
  have hexit : exit = firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries absorbed XZ) (k+1) -
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed X) (k+1) := by
    have h := hlog
    simp only [] at h
    rw [hX, hXZ] at h
    simp only [exit, mapIn, Y]
    rw [← h]
    simp
    rfl
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [uvPlaneExitRowBridge_test_positivePart ix (word u),
    uvPlaneExitRowBridge_test_positivePart ix (word u), ← mul_sub, ← map_sub, hexit]

end TiltedIsing.Impl.RG.Packet3
