-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSectionComparisonOnMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionOwnerBall
import Mathlib.Tactic

/-! # The consumer's finite-section comparison is the slotted section comparison

On the selected member and for the root-centred owner data of `UVSectionOwnerBall`, the comparison
`physicalT3UVSectionDerivativeComparison` of `UVFieldSectionWindowLimit` at order `k+1` and an even
chart degree equals `uvFieldSlottedSectionComparison` with an arbitrary length function and the
literal planar exit. This is the `physicalT3_uvSlottedSectionComparison_eq_originalSection_of_memberReserves` with `U₀` the native
window of the cutoff, `Uₙ` the endpoints of kept window inputs, `keep` the kept predicate and
`owners` the root-based matched site lift; no estimate enters (Plan B).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge PowerSeries Transfer Weak51
open scoped Classical ENNReal Matrix FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

local instance uvSectionSlottedIdentityOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The native endpoints of kept window inputs lie in the native window of a large cutoff. -/
theorem uvSectionEndpoints_subset_window {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : RGTorusShape) (root : HexCoord) (patch : Finset HexVertex) (n : ℕ)
    (hn : Fintype.card (UVNativeFieldEndpoint T) ≤ n) :
    uvSectionEndpoints D T root patch ⊆ uvNativeFieldEndpointWindow T n := fun p _ =>
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Fintype.equivFin _ p).isLt.trans_le hn⟩

/-- At every positive order and even degree the consumer's finite-section comparison is the slotted
section comparison for the root-centred owner data, with every length function. -/
theorem physicalT3_uvSectionDerivativeComparison_eq_slottedSectionComparison_of_memberReserves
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
    (frame : LastModeMovingCoordinates T G.twist)
    {mₙ : ℕ} (ixₙ : Fin mₙ ≃ JetLeg × (Pt ⧸ torusFirstStepModePeriodLattice T))
    (rNative : ℝ) (t : ℕ × Finset HexVertex)
    (hn : Fintype.card (UVNativeFieldEndpoint T) ≤ t.1)
    (hpatch : t.2 = patch.image firstTreePatchVertexEquiv)
    (sectionSites : ℕ × Finset HexVertex → Finset Pt) (hsec : sectionSites t = V)
    (U₀ Uₙ : Finset (UVNativeFieldEndpoint T))
    (hU₀ : U₀ = uvNativeFieldEndpointWindow T t.1)
    (hUₙ : Uₙ = uvSectionEndpoints D T 0 patch)
    (hRoot : 0 ∈ V)
    (keep : TorusFirstTreesPlanarInput → Prop) [DecidablePred keep]
    (hkeep : keep = UVSectionKeep D T 0)
    (owners : (HexCoord ⧸ rgPeriodLattice T.basis) → HexCoord)
    (howners : owners = uvSectionOwners T 0)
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
    ∀ len : Equiv.Perm (Fin (degree+2)) → H → Option ℝ,
    let j : FiniteVolumeJetIndex Γ := ⟨degree, α, q⟩
    let receiveImage := uvFieldSectionImageReceiving G D₀ V hRoot α q receive
    let planeExit := ∑ u : Image, phase u * test u exit
    uvFieldSlottedSectionComparison D β ξ hT G frame O ixₙ (P.cut i) rNative k U₀ Uₙ principal j
      receiveImage len planeExit =
      physicalT3UVSectionDerivativeComparison Q P i y sites hT G frame ixₙ rNative
        sectionSites t (k+1) j := by
  subst hU₀ hUₙ hkeep howners
  have hm := uvSection_exists_matchOwner D T 0 patch
  obtain ⟨t₁, t₂⟩ := t
  obtain rfl : t₂ = patch.image firstTreePatchVertexEquiv := hpatch
  subst hsec
  intro O J C A K R fast B W₀ L _X site g r envelope K₀ _U D₀ Γ pos Image hFinite hFintype
    phase word test I Y lift Bₙ Wₙ f principal receive M hM k
    control hpoint hSpace hScale hEnvelope hUnary hReserve hSmall H hFH mapIn exit len
    j receiveImage planeExit
  let : Fintype Image := hFintype
  let : Fintype H := hFH
  exact physicalT3_uvSlottedSectionComparison_eq_originalSection_of_memberReserves
    Q P i y e sites a c Bmass hBmass hbound E hEnv hρ patch loc x hsite _ ix hd hV cut hcut₂
    hcut he hDegree G hT frame ixₙ rNative _ _
    (uvSectionEndpoints_subset_window D T 0 patch t₁ hn) hRoot _ _
    (fun p hp => hp.owners_eq) hy₀ hy₁ hy₂ slot α q
    hm.choose hm.choose_spec.1 hm.choose_spec.2 M hM k control hpoint hSpace hScale hEnvelope hUnary hReserve hSmall len

end TiltedIsing.Impl.RG.Packet3
