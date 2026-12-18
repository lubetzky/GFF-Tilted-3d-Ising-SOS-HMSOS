-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarLiftedColumns
public import Mathlib.Analysis.Matrix.Normed
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionDenominator
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialInverse

/-! # The physical reduced inverse reserve for the compensator orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical Matrix Matrix.Norms.Operator

/-- The finite compensator factors through one zero-jet black site per
flavour. The transposed reduced correction needed for the white
outgoing wave has the same strict row reserve as the direct correction. -/
theorem uvFieldResidualSection_factorization_of_memberReserves
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves P O M) (j : Fin 2)
    (V : Finset Pt) {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O j V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    ∃ (L : Matrix (Fin m) (V × Fin 2) ℂ) (R : Matrix (V × Fin 2) (Fin m) ℂ),
      J = L * R ∧ ‖R * C.transpose * L‖ ≤ 1/2 := by
  intro C J
  let b (x : V × Fin 2) := ix.symm ((jetBlackLabel x.2, JetMultiIndex.zero), x.1)
  let w (x : V × Fin 2) (a : JetMultiIndex) := ix.symm ((jetWhiteLabel x.2, a), x.1)
  let L : Matrix (V × Fin 2) (Fin m) ℂ := fun x u => if u = b x then 1 else 0
  let R : Matrix (Fin m) (V × Fin 2) ℂ := fun u x => ∑ a : Option (Fin 2),
    if u = w x (a.elim JetMultiIndex.zero JetMultiIndex.unit) then
      lastMode_compensatingJetCoefficient P x.2 a else 0
  let f (a : Fin 2) (x : Pt) := shellInverseFourierInterpolation
    (fun q => vacuumPlanarSectionDiagonal O j a q * vacuumPlanarSectionJet P a q)
    (rgIntegerDisplacement x)
  let F (a : Fin 2) : Matrix V V ℂ := Matrix.of fun x y => f a (x.val-y.val)
  refine ⟨L.transpose, R.transpose, ?_, ?_⟩
  · have hJ : J.transpose = R * L := by
      ext u v
      rw [Matrix.transpose_apply]
      change vacuumPlanarSpatial_windowCompensator P V ix v u = ∑ x, R u x * L x v
      simp only [vacuumPlanarSpatial_windowCompensator, Matrix.sum_apply, L, R, Finset.sum_mul]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro t _
      exact vacuumPlanarSpatial_single_eq_insert_select (b (x,a))
        (w (x,a) (t.elim JetMultiIndex.zero JetMultiIndex.unit)) u v
        (lastMode_compensatingJetCoefficient P a t)
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hJ
  · have hBlock : (L*C)*R = Matrix.blockDiagonal F := by
      have h := (physicalT3_nativeUVSectionFieldReduced_eq_blocks P O hM j V ix).1
      change 1 + (L*C)*R = Matrix.blockDiagonal (fun a => 1 + F a) at h
      have hh : Matrix.blockDiagonal (fun a => 1 + F a) = 1 + Matrix.blockDiagonal F := by
        rw [← Matrix.blockDiagonal_one, ← Matrix.blockDiagonal_add]
        rfl
      rw [hh] at h
      exact add_left_cancel h
    have ht : R.transpose * C.transpose * L.transpose =
        Matrix.blockDiagonal (fun a => (F a).transpose) := by
      have h := congrArg Matrix.transpose hBlock
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.blockDiagonal_transpose,
        Matrix.mul_assoc] using h
    rw [ht, Matrix.linfty_opNorm_blockDiagonal]
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)).mpr fun a => ?_
    change ‖(Matrix.of fun x y : V => f a (y.val-x.val))‖ ≤ (1/2 : ℝ)
    have hS : Summable (fun x => ‖f a x‖) := (hM j a).2.2.1
    have hB : (∑' x, ‖f a x‖) ≤ 1/2 := (hM j a).2.2.2.1
    have hRow (x : Pt) : (fun y : Pt => ‖f a (y-x)‖) =
        fun y => ‖f a ((Equiv.addRight (-x)) y)‖ := by
      funext y
      exact congrArg (fun z => ‖f a z‖) (sub_eq_add_neg y x)
    refine vacuumPlanar_spatialSection_norm_le (fun x y => f a (y-x)) V (by norm_num) ?_ ?_
    · intro x
      rw [hRow x]
      exact (Equiv.addRight (-x)).summable_iff.mpr hS
    · intro x
      rw [hRow x, (Equiv.addRight (-x)).tsum_eq (fun z => ‖f a z‖)]
      exact hB

end TiltedIsing.Impl.RG.Packet3
