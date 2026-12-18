-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarLiftedColumns
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionDenominator
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVResidualDiagonalOrders

/-! # Flavour support of the finite planar compensator resolvent -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical Matrix

/-- The absorbed finite-section compensator uses one zero-jet black row
per site and preserves its flavour on the original white columns. -/
theorem physicalT3_uvResidualSection_entry_zero_of_flavor_ne_or_blackJet_ne_zero
    {m : ℕ} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves P O M)
    (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) (x y : V)
    (b w : Fin 2) (e d : JetMultiIndex)
    (h : b ≠ w ∨ e ≠ JetMultiIndex.zero) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let R := J - J * (C * (1 + J.transpose * C)⁻¹).transpose * J
    R (ix.symm ((jetBlackLabel b,e),x)) (ix.symm ((jetWhiteLabel w,d),y)) = 0 := by
  intro C J R
  let B (p : V × Fin 2) := ix.symm ((jetBlackLabel p.2,JetMultiIndex.zero),p.1)
  let W (p : V × Fin 2) (a : JetMultiIndex) := ix.symm ((jetWhiteLabel p.2,a),p.1)
  let L : Matrix (V × Fin 2) (Fin m) ℂ := fun p u => if u = B p then 1 else 0
  let U : Matrix (Fin m) (V × Fin 2) ℂ := fun u p => ∑ a : Option (Fin 2),
    if u = W p (a.elim JetMultiIndex.zero JetMultiIndex.unit) then
      lastMode_compensatingJetCoefficient P p.2 a else 0
  let A := 1 + (L * C) * U
  let D := 1 + C.transpose * J
  let block (v : Fin 2) : Matrix V V ℂ := 1 + Matrix.of (fun x y : V =>
    shellInverseFourierInterpolation
      (fun q => vacuumPlanarSectionDiagonal O 0 v q * vacuumPlanarSectionJet P v q)
      (rgIntegerDisplacement (x.val-y.val)))
  have hJ : J.transpose = U * L := by
    ext u v
    rw [Matrix.transpose_apply]
    change vacuumPlanarSpatial_windowCompensator P V ix v u = ∑ p, U u p * L p v
    simp only [vacuumPlanarSpatial_windowCompensator, Matrix.sum_apply, L, U, Finset.sum_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro a _
    exact vacuumPlanarSpatial_single_eq_insert_select (B (z,f))
      (W (z,f) (a.elim JetMultiIndex.zero JetMultiIndex.unit)) u v
      (lastMode_compensatingJetCoefficient P f a)
  have hJt : J = L.transpose * U.transpose := by
    simpa only [Matrix.transpose_transpose, Matrix.transpose_mul] using congrArg Matrix.transpose hJ
  have hF : IsUnit (1 + J.transpose * C).det :=
    isUnit_iff_ne_zero.mpr
      (vacuumPlanarSpatial_sectionAbsorption_of_memberInverseReserves P O M hM 0
        (vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM 0) V ix).1
  have hD : IsUnit D.det := by
    have hDt : (1 + J.transpose * C).transpose = D := by
      simp only [D, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose]
    rw [← hDt, Matrix.det_transpose]
    exact hF
  have hA : IsUnit A.transpose.det := by
    rw [Matrix.det_transpose]
    change IsUnit (1 + L * C * U).det
    rw [Matrix.det_one_add_mul_comm (L * C) U, ← Matrix.mul_assoc, ← hJ]
    exact hF
  have hMove : A.transpose * U.transpose = U.transpose * D := by
    simp only [A, D, hJt, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hInv : A.transpose⁻¹ * U.transpose = U.transpose * D⁻¹ := calc
    _ = A.transpose⁻¹ * (U.transpose * D) * D⁻¹ := by
      rw [Matrix.mul_assoc A.transpose⁻¹, Matrix.mul_nonsing_inv_cancel_right _ _ hD]
    _ = _ := by
      rw [← hMove, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.one_mul]
  have hAbsorbed : R = L.transpose * A.transpose⁻¹ * U.transpose := by
    have hSchur := PhysicalT3Successor.compensatorSchur_eq_rightInverse C J hF.ne_zero
    rw [← Matrix.nonsing_inv_eq_ringInverse] at hSchur
    change R = J * D⁻¹ at hSchur
    rw [hSchur, hJt, Matrix.mul_assoc, ← hInv, ← Matrix.mul_assoc]
  have hBlock : A.transpose⁻¹ = Matrix.blockDiagonal (fun a => (block a)⁻¹.transpose) := by
    rw [← Matrix.transpose_nonsing_inv,
      (physicalT3_nativeUVSectionFieldReduced_eq_blocks P O hM 0 V ix).2,
      Matrix.blockDiagonal_transpose]
  let u := ix.symm ((jetBlackLabel b,e),x)
  let v := ix.symm ((jetWhiteLabel w,d),y)
  change R u v = 0
  rw [hAbsorbed, hBlock, Matrix.mul_assoc]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  by_cases hb : u = B p
  · have hLabel := congrArg (fun z : JetLeg × V => z.1.1) (ix.symm.injective hb)
    have hJet := congrArg (fun z : JetLeg × V => z.1.2) (ix.symm.injective hb)
    have hb' : b = p.2 := by
      apply Fin.ext
      have hv := congrArg Fin.val hLabel
      change 2 * b.val = 2 * p.2.val at hv
      omega
    have he : e = JetMultiIndex.zero := hJet
    have hne : p.2 ≠ w := by simpa only [← hb', he, ne_eq, not_true_eq_false, or_false] using h
    have hU (q : V × Fin 2) (hq : q.2 ≠ w) : U v q = 0 := by
      unfold U
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [ite_eq_right]
      intro hh
      have hLabel := congrArg (fun z : JetLeg × V => z.1.1) (ix.symm.injective hh)
      have hv := congrArg Fin.val hLabel
      change 2 * w.val + 1 = 2 * q.2.val + 1 at hv
      exact hq (Fin.ext (by omega))
    have hProd : ∑ q : V × Fin 2,
        (Matrix.blockDiagonal (fun a => (block a)⁻¹.transpose)) p q *
          U.transpose q v = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases heq : p.2 = q.2
      · rw [Matrix.transpose_apply, hU q (heq ▸ hne), mul_zero]
      · rw [Matrix.blockDiagonal_apply_ne _ _ _ heq, zero_mul]
    rw [Matrix.mul_apply, hProd, mul_zero]
  · rw [Matrix.transpose_apply, show L p u = 0 from ite_eq_right hb, zero_mul]

end TiltedIsing.Impl.RG.Packet3
