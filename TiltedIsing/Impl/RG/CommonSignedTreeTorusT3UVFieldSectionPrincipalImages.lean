-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionTaggedRoot
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionReadbackMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPrincipalSectionHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionAbsorbedImages

/-! # Signed native-history readback over the finite planar receiving images -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge PowerSeries Transfer Weak51
open scoped Classical ENNReal Matrix FirstSourceGaussianBanach

local instance uvFieldPrincipalImagesOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- A positive-degree ordered receiving test ignores the scalar
projection of the absorbed logarithm. -/
private theorem uvFieldSectionTest_positivePart {m d : ℕ} {V : Finset Pt}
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

/-- At the pinned chart coordinate, the sum of the matched principal
history tests over all section images is the literal sectioned planar
row plus the signed primitive omission. The same image phases multiply
the original rows and the omitted tuples. -/
theorem physicalT3_uvPlanarSection_principalImageSum_eq_row_add_exit_of_memberReserves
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
    (patch : Finset HexVertex) {n d : ℕ}
    (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    (V : Finset Pt) {m degree : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hd : ∀ v : V, sites.symm (-v.val) < d)
    (hV : ∀ v : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V v ∈ firstTreeWindowSupport sites d)
    (cut : ℕ) (hcut₂ : 2 ≤ 2*cut) (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (he : Even (degree+2)) (hDegree : degree+2 ≤ 2*cut)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (hT : T ∈ D.tori)
    (Uₙ : Finset (UVNativeFieldEndpoint T))
    (keep : TorusFirstTreesPlanarInput → Prop) [DecidablePred keep]
    (owners : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    (hOwners : ∀ p, keep p → ∀ v ∈ p.support,
      owners (↑v.1 : HexCoord ⧸ rgPeriodLattice T.basis) = v.1)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (slot : Fin (2*m))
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
    let site := fast + Matrix.of (fun u v => ∑ a, ∑ b, B u a * K a b * W v b)
    let absorbed := (externalCovarianceFunctional site).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (R.comp L))).toLinearMap
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let r := infraredScale O.shell 0
    let envelope := vacuumPlanarCompensatedEnvelope E
      (JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val))
    let K₀ := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites
      (patch.image firstTreePatchVertexEquiv)
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀ j) []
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
    let I := ↥(vacuumPlanarWindowInputs patch)
    let Y (p : I) := vacuumPlanarWindowInput loc
      (vacuumPlanarWindowAmplitude D β ξ (P.K i).weights e 0) p.val
    let lift := owners ∘ rgBerezinCoordinateIndex T
    let Bₙ (j : Fin (Fintype.card X[T])) (a : Fin n) :=
      if a = loc (whiteVertex (lift j)) then torusFirstTreesWhiteSiteGauge G.twist (lift j) else 0
    let Wₙ (j : Fin (Fintype.card X[T])) (a : Fin n) :=
      if a = loc (blackVertex (lift j)) then torusFirstTreesBlackSiteGauge G.twist (lift j) else 0
    let f := firstStepGaussianLinearGeneratorMap Bₙ Wₙ
    let principal := Matrix.of fun j l =>
      torusFirstTreesWhiteSiteGauge G.twist (lift j) *
        site (loc (whiteVertex (lift j))) (loc (blackVertex (lift l))) *
        torusFirstTreesBlackSiteGauge G.twist (lift l)
    let receive (p : Fin (Fintype.card X[T]) × Fin 2) (u : JetLeg × V) :=
      (R.comp L).comp f (physicalTorusOuterWordVector p) (uvResidualSectionSlot ix u)
    ∀ matchOwner : ↥Uₙ ≃ {p : I // keep p.val},
    (∀ p : Uₙ, ∃ hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        ((matchOwner p).val.val.support : Set HexVertex),
      p.val.map id Subtype.val = (matchOwner p).val.val.project T hi) →
    (∀ p : Uₙ, ∀ A, (matchOwner p).val.val = .inl A →
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset A) : Set HexCoord) ∧
      (rgTorusPatternSize (torusFirstTreesInputPattern p.val) : ℝ) < D.cstar * (T.scale : ℝ)) →
    ∀ M : ℝ, VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) O M →
    ∀ k : ℕ,
    JetKernelTreeShellControl g κ r Ci Cg →
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) →
    κ * Real.sqrt r ≤ a.val → r ≤ 1 →
    envelope.FiniteAt κ ρ r →
    1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    (Ci / Cg) * (envelope.normAt κ ρ r).toReal / 2 < 1 →
    let H := UVNativeFieldHistory T k
    let : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
    let mapIn := ExteriorAlgebra.map (LinearMap.id.prod (R.comp L))
    let exit := -(∑ p ∈ Finset.univ.filter (fun p : Fin (k+1) → I => ¬ ∀ v, keep (p v).val),
      (((k+1).factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant site (fun v => mapIn (Y (p v))))
    (∑ u : Image, phase u *
      ∑ h ∈ Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ Uₙ),
        ∑ σ : Equiv.Perm (Fin (degree+2)), (σ.sign : ℂ) *
          uvFieldPrincipalHistoryRow D β ξ hT (P.cut i) G.twist principal receive h (word u ∘ σ)) =
      uvFieldPlanarTaggedImageRow G D₀ g U (k+1) ⟨degree, α, q⟩ +
        ∑ u : Image, phase u * test u exit := by
  intro O J C A K R fast B W₀ L X site absorbed g r envelope K₀ U D₀ Γ pos Image hFinite hFintype
    phase word test I Y lift Bₙ Wₙ f principal receive matchOwner hproj hsmall M hM k
    control hpoint hSpace hScale hEnvelope hUnary hReserve hSmall H hFH mapIn exit
  let : Fintype Image := hFintype
  let : Fintype H := hFH
  have hImage := physicalT3_uvPlanarTaggedSection_imageRow_eq_absorbed_of_memberReserves
    Q P i y e sites a c Bmass hBmass hbound E hEnv hρ patch loc x hsite V ix hd hV cut hcut₂
    hcut he hDegree G α q M hM (k+1) (Nat.succ_ne_zero k) control hpoint hSpace hScale
    hEnvelope hUnary hReserve hSmall
  have hY : (∑ p : I, Y p) = X :=
    Finset.sum_coe_sort (vacuumPlanarWindowInputs patch)
      (vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ (P.K i).weights e 0))
  let log (Z : Algebra n) : Algebra m :=
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed Z) (k+1)
  let principalTest (u : Image) : ℂ :=
    ∑ h ∈ Finset.univ.filter (fun h : H => ∀ v, h.val.1 v ∈ Uₙ),
      ∑ σ : Equiv.Perm (Fin (degree+2)), (σ.sign : ℂ) *
        uvFieldPrincipalHistoryRow D β ξ hT (P.cut i) G.twist principal receive h (word u ∘ σ)
  have hTest (u : Image) : principalTest u =
      test u (vacuumPlanarSpatial_positivePart m (log X)) + test u exit := by
    have hWord : principalTest u = test u (log (∑ p : I, Y p)) + test u exit :=
      physicalT3_uvMaskedPrincipal_word_eq_plane_add_exit_of_section
        D β hβ ξ hξ P i hT G.twist hy₀ hy₁ hy₂ Uₙ e patch keep owners hOwners loc site
        (R.comp L) ix (word u) slot k matchOwner hproj hsmall
    rw [hWord, hY]
    exact congrArg (fun z : ℂ => z + test u exit)
      (uvFieldSectionTest_positivePart ix (word u) (log X)).symm
  calc
    _ = ∑ u : Image, phase u * (test u (vacuumPlanarSpatial_positivePart m (log X)) +
        test u exit) := Finset.sum_congr rfl fun u _ => congrArg (phase u * ·) (hTest u)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      exact congrArg (fun z : ℂ => z + ∑ u : Image, phase u * test u exit) hImage.symm

end TiltedIsing.Impl.RG.Packet3
