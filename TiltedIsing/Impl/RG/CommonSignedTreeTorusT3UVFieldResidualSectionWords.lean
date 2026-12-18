-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionMatrix
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionReserves
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldResidualSectionNeumann
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVResidualDiagonalOrders
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionAbsorption

/-! # Ordered receiving tests of the finite-section compensator series -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix Matrix.Norms.Operator

/-- The finite-section tagged colour series reads the resolvent on every
ordered exterior word. The word can carry either order of the two colours
and any jet labels. The section cutoff used for the finite log identity
can be chosen after the receiving degree. -/
theorem physicalT3_uvFieldResidualSection_word_hasSum_of_memberReserves
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (window : Finset HexVertex) (V : Finset Pt) {m n : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hn : 2 ≤ n) (word : Fin n → JetLeg × V)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast i) y) (P.O i y) M) :
    let O := P.O i y
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let K := physicalT3NativeUVPlanarCompensatedWindowRaw Q P i y sites window
    let U (j : ℕ) := vacuumPlanarSpatialRestrict V (fun _ => K j) []
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast i) y) V ix
    HasSum (fun r : ℕ => ((r+1).factorial : ℂ)⁻¹ *
      (∑' e : JetKernelOneStepColorDatum (r+1),
        physicalT3NativeUVPlanarTaggedColor g e U 0 n
          (fun j => (word j).1) (fun j => (word j).2.val)))
      (uvFieldSectionCoefficientTest word
        (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))
          (bilinearForm m (J - J * (C * (1 + J.transpose * C)⁻¹).transpose * J)))) := by
  intro O g K U C J
  let setup := sourceFastSetup (P.fast i) y
  have hC : vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix = C := by
    unfold vacuumPlanarSpatial_sectionCutoffMatrix
    rw [vacuumPlanarSpatial_sectionDiagonal_zero]
  obtain ⟨L, R, hJ, hNorm⟩ := uvFieldResidualSection_factorization_of_memberReserves
    setup O hM 0 V ix
  rw [hC] at hNorm
  have hMat := uvFieldResidualSection_hasSum_matrixPowers_of_reducedNorm
    C L R (hNorm.trans_lt (by norm_num))
  change HasSum (fun r : ℕ => L * R * (-(C.transpose * (L * R)))^r)
    (L * R * (1 + C.transpose * (L * R))⁻¹) at hMat
  rw [← hJ] at hMat
  have hDet : (1 + J.transpose * C).det ≠ 0 := by
    rw [← hC]
    exact (vacuumPlanarSpatial_sectionAbsorption_of_memberInverseReserves setup O M hM 0
      (vacuumPlanarSpatial_sectionDiagonal_white_integrable setup O hM 0) V ix).1
  have hSchur := PhysicalT3Successor.compensatorSchur_eq_rightInverse C J hDet
  rw [← Matrix.nonsing_inv_eq_ringInverse] at hSchur
  rw [hSchur]
  let bilinear : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Algebra m :=
    { toFun := bilinearForm m
      map_add' := fun A B => by simp [bilinearForm, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c A => by simp [bilinearForm, Finset.smul_sum, mul_smul] }
  let read : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] ℂ :=
    (uvFieldSectionCoefficientTest word).comp
      ((ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (uvResidualSectionSlot ix))).toLinearMap.comp
        bilinear)
  refine (read.toContinuousLinearMap.hasSum hMat).congr_fun fun r => ?_
  let cut := Fintype.card (JetLeg × V) + n
  have hcut : Fintype.card (JetLeg × V) ≤ 2*cut := by omega
  have hquad : 2 ≤ 2*cut := by omega
  have hd : n ∈ Finset.Icc 2 ((r+1)*(2*cut)) :=
    Finset.mem_Icc.mpr ⟨hn, (show n ≤ 2*cut by omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))⟩
  exact physicalT3_uvFieldResidualSectionOrder_coordinate_eq_test Q P i y sites window
    V ix r cut n hcut hquad hd word

end TiltedIsing.Impl.RG.Packet3
