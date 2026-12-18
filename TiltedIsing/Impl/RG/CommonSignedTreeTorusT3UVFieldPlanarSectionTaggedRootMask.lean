-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionAbsorbedWordMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarCompensatedWindowMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionRootGrouping
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionCarry

/-! # Absorb the original tagged planar roots on the finite physical section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge PowerSeries Transfer Weak51
open scoped Classical Matrix FirstSourceGaussianBanach

local instance uvFieldPlanarSectionRootOccurrenceOrderMask : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- On the literal plane patch and at positive primitive order, the
complete signed tagged root sum reads the absorbed log before projection.
The ordered test retains both the jet label and the location, and the
unary decomposition accounts for the carry exactly once. -/
theorem physicalT3_masked_uvPlanarTaggedSection_root_tsum_eq_absorbed_of_memberReserves
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (e : Fin 2 → CoefficientRgEdge)
    (sites : ℕ ≃ HexCoord) (patch : Finset HexVertex) (Z : Finset TorusFirstTreesPlanarInput)
    (hZ : ∀ a ∈ Z, a.support ⊆ patch) {n d : ℕ}
    (loc : HexVertex → Fin n) (x : Fin n → Pt)
    (hsite : ∀ v ∈ patch, x (loc v) = torusFirstStepModeCoordinates v.1)
    (V : Finset Pt) {m degree : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hd : ∀ v : V, sites.symm (-v.val) < d)
    (hV : ∀ v : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V v ∈ firstTreeWindowSupport sites d)
    (cut : ℕ) (hcut₂ : 2 ≤ 2*cut) (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (he : Even (degree+2)) (hDegree : degree+2 ≤ 2*cut) (word : Fin (degree+2) → JetLeg × V) :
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
    let K₀ := physicalT3NativeUVPlanarCompensatedWindowRawMask Q P i y sites
      (uvPlanarFitsIn Z)
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K₀ j) []
    let test := (uvFieldSectionCoefficientTest word).comp
      (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))).toLinearMap
    ∀ M : ℝ, VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) O M →
    ∀ k : ℕ, k ≠ 0 →
      let row (j : OrderedFieldRoot) := physicalT3NativeUVPlanarTaggedRoot g U k j (degree+2)
        (fun q => (word q).1) (fun q => (word q).2.val)
      Summable row →
      (∑' j, row j) = test (vacuumPlanarSpatial_positivePart m
        (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed X) k)) := by
  intro O J C A K R fast B W L X site absorbed g K₀ U test M hM k hk row hRoot
  let a : Fin (degree+2) → JetLeg := fun j => (word j).1
  let z : Fin (degree+2) → Pt := fun j => (word j).2.val
  have hCut : ∀ l (α : Fin l → JetLeg) q, 2*cut < l → U k l α q = 0 :=
    fun l α q h => physicalT3_nativeUVPlanarCompensatedSectionMask_eq_zero_of_card_lt
      Q P i y sites (uvPlanarFitsIn Z) V k l (hcut.trans_lt h) α q
  have hx : ∀ j, z j ∈ V := fun j => (word j).2.property
  have hAlt : jetKernelOneStepAlternating (U k (degree+2)) a z = U k (degree+2) a z := by
    apply vacuumPlanarSpatial_correctionCarry_eq
    intro σ
    have hx₁ : ∀ j, (z ∘ σ) j ∈ V := fun j => hx (σ j)
    simp only [U, vacuumPlanarSpatialRestrict, ite_eq_left hx, ite_eq_left hx₁]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp only [K₀, physicalT3NativeUVPlanarCompensatedWindowRawMask,
      physicalT3NativeUVPlanarOuterWindowRawMask]
    exact vacuumPlanarSpatial_zeroJetInput_reindex _ _ a z σ
  have hGrouped := uvFieldPlanarTaggedRoot_tsum_eq_correctionOrders_of_cutoff
    g U k cut degree he hDegree a z hCut hAlt hRoot
  have hSeries := physicalT3_masked_uvFieldPlanarSectionWord_hasSum_absorbed_of_memberReserves
    Q P i y e sites patch Z hZ loc x hsite V ix hd hV cut hcut₂ hcut (by omega) hDegree word M hM k hk
  rw [← hSeries.tsum_eq, hSeries.summable.tsum_eq_zero_add]
  simpa only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    using hGrouped

end TiltedIsing.Impl.RG.Packet3
