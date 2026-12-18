-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldBerezin
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
import Mathlib.Tactic

/-! # Completing the finite quadratic with the outgoing fields retained -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- A bilinear form on two families of generators in a common carrier. -/
@[expose] noncomputable def vacuumPlanarSpatial_fieldQuadratic
    {I J M : Type*} [Fintype I] [Fintype J] [AddCommGroup M] [Module ℂ M]
    (K : Matrix I J ℂ) (b : I → M) (w : J → M) : ExteriorAlgebra ℂ M :=
  ∑ i, ∑ j, K i j • (ExteriorAlgebra.ι ℂ (b i) * ExteriorAlgebra.ι ℂ (w j))

private theorem fieldQuadratic_add_matrix
    {I J M : Type*} [Fintype I] [Fintype J] [AddCommGroup M] [Module ℂ M]
    (K L : Matrix I J ℂ) (b : I → M) (w : J → M) :
    vacuumPlanarSpatial_fieldQuadratic (K+L) b w =
      vacuumPlanarSpatial_fieldQuadratic K b w + vacuumPlanarSpatial_fieldQuadratic L b w := by
  simp only [vacuumPlanarSpatial_fieldQuadratic, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem fieldQuadratic_add_left
    {I J M : Type*} [Fintype I] [Fintype J] [AddCommGroup M] [Module ℂ M]
    (K : Matrix I J ℂ) (b b' : I → M) (w : J → M) :
    vacuumPlanarSpatial_fieldQuadratic K (b+b') w =
      vacuumPlanarSpatial_fieldQuadratic K b w + vacuumPlanarSpatial_fieldQuadratic K b' w := by
  simp only [vacuumPlanarSpatial_fieldQuadratic, Pi.add_apply, map_add, add_mul, smul_add,
    Finset.sum_add_distrib]

private theorem fieldQuadratic_add_right
    {I J M : Type*} [Fintype I] [Fintype J] [AddCommGroup M] [Module ℂ M]
    (K : Matrix I J ℂ) (b : I → M) (w w' : J → M) :
    vacuumPlanarSpatial_fieldQuadratic K b (w+w') =
      vacuumPlanarSpatial_fieldQuadratic K b w + vacuumPlanarSpatial_fieldQuadratic K b w' := by
  simp only [vacuumPlanarSpatial_fieldQuadratic, Pi.add_apply, map_add, mul_add, smul_add,
    Finset.sum_add_distrib]

private theorem fieldQuadratic_scale_left
    {I J A M : Type*} [Fintype I] [Fintype J] [Fintype A] [AddCommGroup M] [Module ℂ M]
    (K : Matrix I J ℂ) (P : Matrix I A ℂ) (b : A → M) (w : J → M) :
    vacuumPlanarSpatial_fieldQuadratic K (fun i => ∑ a, P i a • b a) w =
      vacuumPlanarSpatial_fieldQuadratic (P.transpose * K) b w := by
  unfold vacuumPlanarSpatial_fieldQuadratic
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum,
    smul_smul, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (K i j)]

private theorem fieldQuadratic_scale_right
    {I J A M : Type*} [Fintype I] [Fintype J] [Fintype A] [AddCommGroup M] [Module ℂ M]
    (K : Matrix I J ℂ) (P : Matrix J A ℂ) (b : I → M) (w : A → M) :
    vacuumPlanarSpatial_fieldQuadratic K b (fun j => ∑ a, P j a • w a) =
      vacuumPlanarSpatial_fieldQuadratic (K * P) b w := by
  unfold vacuumPlanarSpatial_fieldQuadratic
  simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, Finset.smul_sum,
    smul_smul, Matrix.mul_apply, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

private theorem fieldQuadratic_zero
    {I J M : Type*} [Fintype I] [Fintype J] [AddCommGroup M] [Module ℂ M]
    (b : I → M) (w : J → M) :
    vacuumPlanarSpatial_fieldQuadratic 0 b w = 0 := by
  simp [vacuumPlanarSpatial_fieldQuadratic]

/-- The two exterior mixed quadratics cancel under the fast shift.
The remaining exterior quadratic retains the transposed black shift
on its first index. -/
theorem vacuumPlanarSpatial_completeFieldQuadratic
    {I M : Type*} [Fintype I] [AddCommGroup M] [Module ℂ M]
    (K J P Q : Matrix I I ℂ)
    (hp : P.transpose * (K + J) + J = 0)
    (hq : (K + J) * Q + J = 0)
    (b w B W : I → M) :
    let b' : I → M := b + fun i => ∑ a, P i a • B a
    let w' : I → M := w + fun i => ∑ a, Q i a • W a
    vacuumPlanarSpatial_fieldQuadratic K b' w' +
      vacuumPlanarSpatial_fieldQuadratic J (b'+B) (w'+W) =
      vacuumPlanarSpatial_fieldQuadratic (K+J) b w +
        vacuumPlanarSpatial_fieldQuadratic (P.transpose * J + J) B W := by
  intro b' w'
  let F := @vacuumPlanarSpatial_fieldQuadratic I I M _ _ _ _
  change F K b' w' + F J (b'+B) (w'+W) = _
  calc
    _ = F (K+J) b' w' + F J b' W + (F J B w' + F J B W) := by
      simp only [F, fieldQuadratic_add_left, fieldQuadratic_add_right, fieldQuadratic_add_matrix]
      abel
    _ = F (K+J) b w + (F ((K+J)*Q) b W + F J b W) +
        (F (P.transpose*(K+J)) B w + F J B w) +
        (F ((P.transpose*(K+J))*Q) B W + F (J*Q) B W) +
        (F (P.transpose*J) B W + F J B W) := by
      simp only [b',w',F,fieldQuadratic_add_left,fieldQuadratic_add_right,
        fieldQuadratic_scale_left,fieldQuadratic_scale_right,Matrix.mul_assoc]
      abel
    _ = _ := by
      simp only [F, ← fieldQuadratic_add_matrix, hq, hp, ← Matrix.add_mul,
        Matrix.zero_mul, fieldQuadratic_zero, add_zero]

end TiltedIsing.Impl.RG.Packet3

