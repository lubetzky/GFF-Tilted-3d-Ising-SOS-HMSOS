-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeTwoSource
public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import Mathlib.Tactic

/-! # The finite ultraviolet joint density in transferred modes -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Finset TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The two separate transfer labels of the actual finite-cutoff native
joint insertion, in the Fourier units of the point density. Its scalar
part is the ultraviolet covariance, and its positive exterior part
provides the joint input for the infrared receiving steps. -/
@[expose] noncomputable def nativeUVJointDensityMode
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (w₁ w₂ : ℤˣ) (n₁ n₂ : ℤ × ℤ) : Alg (irDim (packet7InitialRadius D) L) :=
  let P := packet7C3Parameters D
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius D
  let F := (gmt20NativeRestrictModes b c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let density w n := (P.Z : ℂ)⁻¹ • substitute (packet7C3WardDensityMode D L N w n)
  mixedLogInsertionLinear F U (density w₂ n₂) (density w₁ n₁, 0)

private theorem mixedLogInsertionLinear_zero_joint_eq
    {m n : ℕ} (F : Alg m →ₗ[ℂ] Alg n) (U X Y : Alg m) :
    let M := (normalizedWeightInsertion (F U)).comp (F.comp (LinearMap.mulLeft ℂ U))
    mixedLogInsertionLinear F U Y (X, 0) = M (X * Y) - M X * M Y := by
  intro M
  simp only [mixedLogInsertionLinear, LinearMap.coprod_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, map_zero, add_zero]
  rfl

/-- The finite Fourier reconstruction of the actual two-point UV insertion
retains the full exterior algebra value, including the joint endpoint.
The same norm and field factors occur for each label before the mixed log. -/
theorem nativeUVJointInsertion_eq_sum_densityModes
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (w₁ w₂ : ℤˣ) (x y : ℝ × ℝ) :
    nativeUVJointInsertion D g L N w₁ w₂ x y =
      ∑ n ∈ packet7C3WardTransferSet L N, ∑ k ∈ packet7C3WardTransferSet L N,
        (packet7C3WardDensityPhase D L n x * packet7C3WardDensityPhase D L k y) •
          nativeUVJointDensityMode D g L N w₁ w₂ n k := by
  let P := packet7C3Parameters D
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius D
  let F := (gmt20NativeRestrictModes b c L).toLinearMap.comp
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N))
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let M := (normalizedWeightInsertion (F U)).comp (F.comp (LinearMap.mulLeft ℂ U))
  let density w n := (P.Z : ℂ)⁻¹ • substitute (packet7C3WardDensityMode D L N w n)
  let point w z := (P.Z : ℂ)⁻¹ • substitute
    (packet7C3PointField D L N true w z * packet7C3PointField D L N false w z)
  let S := packet7C3WardTransferSet L N
  let B : Alg (irDim b L) →ₗ[ℂ] Alg (irDim b L) →ₗ[ℂ] Alg (irDim c L) :=
    LinearMap.mk₂ ℂ (fun X Y => M (X * Y) - M X * M Y)
      (fun X X' Y => by simp only [add_mul, map_add]; abel)
      (fun a X Y => by simp only [map_smul, smul_mul_assoc, smul_sub])
      (fun X Y Y' => by simp only [mul_add, map_add]; abel)
      (fun a X Y => by simp only [map_smul, mul_smul_comm, smul_sub])
  have hPoint (w : ℤˣ) (z : ℝ × ℝ) :
      point w z = ∑ n ∈ S, packet7C3WardDensityPhase D L n z • density w n := by
    dsimp only [point, S, density]
    rw [packet7C3Ward_pointDensity_eq_fourierSum]
    simp only [map_sum, map_smul, smul_sum, smul_smul]
    exact sum_congr rfl fun n _ => by
      rw [mul_comm ((P.Z : ℂ)⁻¹) (packet7C3WardDensityPhase D L n z)]
  have hB (X Y : Alg (irDim b L)) : mixedLogInsertionLinear F U Y (X, 0) = B X Y :=
    mixedLogInsertionLinear_zero_joint_eq F U X Y
  change mixedLogInsertionLinear F U (point w₂ y) (point w₁ x, 0) =
    ∑ n ∈ S, ∑ k ∈ S,
      (packet7C3WardDensityPhase D L n x * packet7C3WardDensityPhase D L k y) •
        mixedLogInsertionLinear F U (density w₂ k) (density w₁ n, 0)
  simp only [hB, hPoint, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun n _ => sum_congr rfl fun k _ => by
    rw [mul_comm (packet7C3WardDensityPhase D L k y) (packet7C3WardDensityPhase D L n x)]

end TiltedIsing.Impl.Reference.Packet7R1
