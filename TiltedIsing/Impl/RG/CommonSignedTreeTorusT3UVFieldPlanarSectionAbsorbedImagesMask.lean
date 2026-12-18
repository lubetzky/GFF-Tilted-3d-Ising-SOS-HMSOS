-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionTaggedRootMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionMemberMassMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionTaggedRoot
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionImages
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionReadbackMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionMemberMass

/-! # Ordered absorbed-log readback of a complete sectioned image fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge PowerSeries Transfer Weak51
open scoped Classical ENNReal Matrix FirstSourceGaussianBanach

local instance uvFieldPlanarAbsorbedImageOccurrenceOrderMask : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- At a positive primitive order, the physical planar section has a
finite image readback with the exact absorbed covariance and the original
jet-labelled word at each image. Every nonroot image phase is retained. -/
theorem physicalT3_masked_uvPlanarTaggedSection_imageRow_eq_absorbed_of_memberReserves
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
    (patch : Finset HexVertex) (Z : Finset TorusFirstTreesPlanarInput)
    (hZ : ∀ a ∈ Z, a.support ⊆ patch) {n d : ℕ}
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
    let X := ∑ w ∈ Z,
      vacuumPlanarWindowInput loc (vacuumPlanarWindowAmplitude D β ξ (P.K i).weights e 0) w
    let site := fast + Matrix.of (fun u v => ∑ a, ∑ b, B u a * K a b * W v b)
    let absorbed := (externalCovarianceFunctional site).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (R.comp L))).toLinearMap
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let r := infraredScale O.shell 0
    let envelope := vacuumPlanarCompensatedEnvelope E
      (JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet y.val))
    let K₀ := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
      (uvPlanarFitsIn Z)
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
    ∀ M : ℝ, VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) O M →
    ∀ (k : ℕ), k ≠ 0 →
    JetKernelTreeShellControl g κ r Ci Cg →
    (∀ u v : JetLeg × Pt, ‖g.value u v‖ * jetKernelOneStepLineWeight κ r (u.2-v.2) ≤
      Cp * r ^ (1 + (u.1.2.order + v.1.2.order))) →
    κ * Real.sqrt r ≤ a.val → r ≤ 1 →
    envelope.FiniteAt κ ρ r →
    1 / Real.sqrt 2 + Real.sqrt Cg / ρ ≤ 4/5 →
    1 / Real.sqrt 2 + 4 * (Real.sqrt Cg / ρ) ≤ 1 →
    (Ci / Cg) * (envelope.normAt κ ρ r).toReal / 2 < 1 →
    uvFieldPlanarTaggedImageRow G D₀ g U k ⟨degree, α, q⟩ =
      ∑ u : Image, phase u * test u (vacuumPlanarSpatial_positivePart m
        (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed X) k)) := by
  intro O J C A K R fast B W L X site absorbed g r envelope K₀ U D₀ Γ pos Image hFinite hFintype
    phase word test M hM k hk control hpoint hSpace hScale hFiniteEnvelope hUnary hReserve hSmall
  obtain ⟨hMass, hK, hHistory⟩ :=
    physicalT3_masked_uvPlanarSection_historyMass_of_memberEnvelope
      Q P i y sites a c Bmass hBmass hbound E hEnv hρ control hpoint hSpace hScale
      hFiniteEnvelope hUnary hReserve hSmall
  let read (u : Image) := test u (vacuumPlanarSpatial_positivePart m
    (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed X) k))
  refine uvFieldPlanarTaggedImageRow_section_eq_sum_of_childMass_and_rootReadback
    G D₀ g K₀ k V envelope.value control.kappa_nonneg hρ (half_pos control.scale_pos)
    hMass (hK k (uvPlanarFitsIn Z)) hHistory ⟨degree, α, q⟩ read ?_
  intro u hu
  exact physicalT3_masked_uvPlanarTaggedSection_root_tsum_eq_absorbed_of_memberReserves
    Q P i y e sites patch Z hZ loc x hsite V ix hd hV cut hcut₂ hcut he hDegree (word u) M hM k hk hu

end TiltedIsing.Impl.RG.Packet3
