-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionCoefficientMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarTaggedReadoutMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldPlanarSectionCoefficient

/-! # Absorbed readback of the signed planar section at an ordered word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge PowerSeries Transfer Weak51
open scoped Classical Matrix FirstSourceGaussianBanach

local instance uvFieldPlanarSectionUniformAddGroupMask (d : ℕ) : IsUniformAddGroup (Algebra d) :=
  SeminormedAddCommGroup.to_isUniformAddGroup

noncomputable local instance uvFieldPlanarSectionContinuousSMulMask (d : ℕ) :
    ContinuousSMul ℂ (Algebra d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra d).norm_smul_le).continuousSMul

/-- Sum the successive planar correction orders on the original physical
patch at a fixed positive primitive order. The absorbed logarithm is
tested on the independent section generators, retaining derivative labels
and ordered signs. The pure compensator has primitive order zero. -/
theorem physicalT3_masked_uvFieldPlanarSectionWord_hasSum_absorbed_of_memberReserves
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
    (V : Finset Pt) {m nword : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hd : ∀ v : V, sites.symm (-v.val) < d)
    (hV : ∀ v : Fin 2 × V,
      vacuumPlanarSpatial_originalOccurrence V v ∈ firstTreeWindowSupport sites d)
    (cut : ℕ) (hcut₂ : 2 ≤ 2*cut) (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (hn : 2 ≤ nword) (hDegree : nword ≤ 2*cut) (word : Fin nword → JetLeg × V) :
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
      HasSum (fun r : ℕ => ((r+1).factorial : ℂ)⁻¹ *
        ∑' e : JetKernelOneStepColorDatum (r+1),
          physicalT3NativeUVPlanarTaggedColor g e U k nword
            (fun j => (word j).1) (fun j => (word j).2.val))
        (test (vacuumPlanarSpatial_positivePart m
          (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries absorbed X) k))) := by
  intro O J C A K R fast B W L X site absorbed g K₀ U test M hM k hk
  have h := physicalT3_masked_nativeUVPlanarPrimitiveWindowReadout_hasSum_of_memberReserves
    Q P i y e sites patch Z hZ loc x hsite V ix hd hV cut hcut₂ hcut LinearMap.id M hM k hk
  simp only [LinearMap.id_comp, Function.comp_apply, LinearMap.id_apply] at h
  have hSum := test.toContinuousLinearMap.hasSum h
  rw [← hasSum_nat_add_iff' 1] at hSum
  simp only [Finset.sum_range_one, map_zero, sub_zero] at hSum
  refine hSum.congr_fun fun r => ?_
  have hmem : nword ∈ Finset.Icc 2 ((r+1)*(2*cut)) :=
    Finset.mem_Icc.mpr ⟨hn, hDegree.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))⟩
  have hTest := physicalT3_masked_uvFieldPlanarSectionOrder_coordinate_eq_logTest Q P i y sites
    (uvPlanarFitsIn Z) V ix r k cut nword hcut hmem word
  have hRead := physicalT3_masked_nativeUVPlanarPrimitiveLog_eq_retainedDegreeReadout_of_card
    Q P i y sites (uvPlanarFitsIn Z) V ix LinearMap.id r k cut hcut
  dsimp only [Function.comp_apply, LinearMap.id_apply] at hRead
  dsimp only at hTest
  rw [hRead] at hTest
  exact hTest

end TiltedIsing.Impl.RG.Packet3
