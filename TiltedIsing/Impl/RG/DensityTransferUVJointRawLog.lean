-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJoint
public import TiltedIsing.Impl.Reference.NativeUVRawResummation
import TiltedIsing.Impl.Reference.C3WardFreeCalibration
import Mathlib.Tactic

/-! # Reading the joint UV insertion by singleton Fourier tests -/

public section

open Finset TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock

private theorem wardTestedDensity_singleton_inverseArea (D : AdaptedInfraredCutoffData)
    {L : ℝ} (hL : 0 < L) (N : ℤ) (w : ℤˣ) (n : ℤ × ℤ) :
    packet7C3WardTestedDensity D 0 L N w
      (fun p => if p = n then ((L : ℂ)^2)⁻¹ * ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0) =
        ((packet7C3Parameters D).Z : ℂ)⁻¹ • packet7C3WardDensityMode D L N w n := by
  classical
  have hL' : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  unfold packet7C3WardTestedDensity
  rw [packet7C3WardInitialDensity_zero, div_one, sum_eq_single n]
  · dsimp only
    rw [ite_eq_left rfl, smul_smul, ← mul_assoc, mul_inv_cancel₀ hL', one_mul]
  · intro p _ hp
    dsimp only
    rw [ite_eq_right hp, zero_smul]
  · intro hn
    suffices hz : packet7C3WardDensityMode D L N w n = 0 by simp [hz]
    unfold packet7C3WardDensityMode
    dsimp only
    rw [Finset.sum_eq_zero, smul_zero]
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    rw [ite_eq_right]
    rintro ⟨rfl, _⟩
    exact hn (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, rfl⟩)

/-- The full finite joint insertion is the raw marked logarithm with one
singleton Fourier test per source. Each test cancels its Haar area and
places the same inverse field normalization on its density. -/
theorem nativeUVJointDensityMode_eq_rawMixedLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L) (N : ℤ)
    (w₁ w₂ : ℤˣ) (n₁ n₂ : ℤ × ℤ) :
    let a (n p : ℤ × ℤ) :=
      if p = n then ((L : ℂ)^2)⁻¹ * ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
    nativeUVJointDensityMode D g L N w₁ w₂ n₁ n₂ =
      (nativeUVRawWeight D g L N w₁ w₂ (a n₁) (a n₂)).mixedLog := by
  intro a
  have hDensity (w : ℤˣ) (n : ℤ × ℤ) :
      substitute (packet7C3WardTestedDensity D 0 L N w (a n)) =
        ((packet7C3Parameters D).Z : ℂ)⁻¹ • substitute (packet7C3WardDensityMode D L N w n) := by
    rw [show packet7C3WardTestedDensity D 0 L N w (a n) = _ from
      wardTestedDensity_singleton_inverseArea D hL N w n, map_smul]
  unfold nativeUVRawWeight
  dsimp only
  rw [hDensity, hDensity]
  simp only [nativeUVJointDensityMode, Packet7C3MarkedWeight.mixedLog, gmt20NativeUVWeight,
    mixedLogInsertionLinear, LinearMap.coprod_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, map_zero, add_zero, normalizedWeightInsertion, inverseWeight,
    AlgHom.toLinearMap_apply, mul_assoc]

end TiltedIsing.Impl.Reference.Packet7R1
