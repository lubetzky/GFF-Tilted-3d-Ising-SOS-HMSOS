-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJoint
import all TiltedIsing.Impl.Reference.ReceivingParity

/-! # Positive exterior part of the finite joint UV density -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Removing the finite joint scalar leaves an even positive-degree
insertion at the UV exit, with both transfer labels retained. -/
theorem nativeUVJointDensityMode_centered_even
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (w₁ w₂ : ℤˣ) (n₁ n₂ : ℤ × ℤ) :
    let H := nativeUVJointDensityMode D g L N w₁ w₂ n₁ n₂
    let J := H - algebraMap ℂ _ (scalarPart H)
    scalarPart J = 0 ∧ parityMap _ J = J := by
  classical
  intro H J
  let P := packet7C3Parameters D
  let b := gmt20NativeUVRadius N
  let c := packet7InitialRadius D
  let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
  let F := (gmt20NativeRestrictModes b c L).toLinearMap.comp (partialWick C)
  let V : Alg (irDim b L) := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N
  let U : Alg (irDim b L) := expTrunc (substitute V)
  let density (w : ℤˣ) (n : ℤ × ℤ) : Alg (irDim b L) := (P.Z : ℂ)⁻¹ • substitute (packet7C3WardDensityMode D L N w n)
  have hSub (Z : Alg (irDim b L)) (hZ : parityMap _ Z = Z) :
      parityMap _ (substitute Z) = substitute Z := by
    unfold substitute
    rw [parityMap_exteriorMap, hZ]
  have hU : parityMap _ U = U :=
    parityMap_expTrunc (hSub V (parityMap_nativeUVVertex _ _ _ _ _ _))
  have hDensity (w : ℤˣ) (n : ℤ × ℤ) : parityMap _ (density w n) = density w n := by
    simp only [density, map_smul]
    congr 1
    apply hSub
    unfold packet7C3WardDensityMode
    simp only [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp [b, parityMap_phiMode]
  have hF (Z : Alg (irDim b L)) : parityMap _ (F Z) = F (parityMap _ Z) := by
    simp only [F, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    unfold gmt20NativeRestrictModes
    rw [parityMap_exteriorMap, parityMap_partialWick]
  have hEven : parityMap _ H = H := by
    change parityMap _ (mixedLogInsertionLinear F U (density w₂ n₂) (density w₁ n₁, 0)) = _
    change _ = mixedLogInsertionLinear F U (density w₂ n₂) (density w₁ n₁, 0)
    simp only [mixedLogInsertionLinear, LinearMap.comp_apply, LinearMap.coprod_apply,
      LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, map_zero,
      add_zero, normalizedWeightInsertion, inverseWeight, map_sum, map_sub, map_pow,
      map_one, map_mul, map_smul, hF, hU, hDensity]
  exact ⟨by simp only [J, map_sub, scalarPart_algebraMap, sub_self],
    by simp only [J, map_sub, hEven, AlgHom.commutes]⟩

end TiltedIsing.Impl.Reference.Packet7R1
