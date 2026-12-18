-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionSiteLimit
public import Mathlib.RingTheory.PowerSeries.Basic
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarLiftedColumns
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionDenominator
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! # The two flavour determinants of the planar correction section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer PowerSeries
open scoped Matrix

/-- The full correction determinant on the planar jet section reduces to
the two site determinants, in the formal variable that counts corrections. -/
theorem physicalT3_nativeUVPlanarSectionDet_eq_flavourProduct
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (j : Fin 2)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves P O M)
    {m : ℕ} (V : Finset Pt) (ix : Fin m ≃ JetLeg × V) :
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O j V ix
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let f (u : Fin 2) (x : Pt) := shellInverseFourierInterpolation
      (fun q => vacuumPlanarSectionDiagonal O j u q * vacuumPlanarSectionJet P u q)
      (rgIntegerDisplacement x)
    let A (u : Fin 2) : Matrix V V ℂ := Matrix.of (fun x y => f u (x.val-y.val))
    (1 + (X : PowerSeries ℂ) • (J.transpose * C).map PowerSeries.C).det =
      ∏ u, (1 + (X : PowerSeries ℂ) • (A u).map PowerSeries.C).det := by
  classical
  intro C J f A
  let b (x : V × Fin 2) := ix.symm ((jetBlackLabel x.2, JetMultiIndex.zero), x.1)
  let w (x : V × Fin 2) (a : JetMultiIndex) := ix.symm ((jetWhiteLabel x.2, a), x.1)
  let L : Matrix (V × Fin 2) (Fin m) ℂ := fun x v => if v = b x then 1 else 0
  let R : Matrix (Fin m) (V × Fin 2) ℂ := fun u x => ∑ a : Option (Fin 2),
    if u = w x (a.elim JetMultiIndex.zero JetMultiIndex.unit) then
      lastMode_compensatingJetCoefficient P x.2 a else 0
  have hJ : J.transpose = R * L := by
    ext u v
    rw [Matrix.transpose_apply]
    change (vacuumPlanarSpatial_windowCompensator P V ix) v u = ∑ x, R u x * L x v
    simp only [vacuumPlanarSpatial_windowCompensator, Matrix.sum_apply, R, L, Finset.sum_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro a _
    exact vacuumPlanarSpatial_single_eq_insert_select (b (x,g))
      (w (x,g) (a.elim JetMultiIndex.zero JetMultiIndex.unit)) u v
      (lastMode_compensatingJetCoefficient P g a)
  have hBlock : (L * C) * R = Matrix.blockDiagonal A := by
    have h := (physicalT3_nativeUVSectionFieldReduced_eq_blocks P O hM j V ix).1
    change 1 + (L * C) * R =
      Matrix.blockDiagonal ((1 : Fin 2 → Matrix V V ℂ) + A) at h
    rw [Matrix.blockDiagonal_add, Matrix.blockDiagonal_one] at h
    exact add_left_cancel h
  rw [hJ, Matrix.mul_assoc, Matrix.map_mul, ← Matrix.smul_mul,
    Matrix.det_one_add_mul_comm, Matrix.mul_smul, ← Matrix.map_mul, hBlock]
  have hb :
      (1 + (X : PowerSeries ℂ) • (Matrix.blockDiagonal A).map PowerSeries.C) =
        Matrix.blockDiagonal (fun u => 1 + (X : PowerSeries ℂ) • (A u).map PowerSeries.C) := by
    ext ⟨x,u⟩ ⟨y,v⟩
    by_cases h : u = v
    · subst v
      simp [Matrix.blockDiagonal_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    · have hp : (x,u) ≠ (y,v) := fun he => h (congrArg Prod.snd he)
      simp [Matrix.blockDiagonal_apply, Matrix.add_apply, Matrix.smul_apply, h, hp]
  rw [hb, Matrix.det_blockDiagonal]

end TiltedIsing.Impl.RG.Packet3
