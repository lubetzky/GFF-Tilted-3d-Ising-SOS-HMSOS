-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUV
public import TiltedIsing.Impl.Reference.C3WardAbsorbed
import all TiltedIsing.Impl.RG.DensityTransferUVJointRawLog
import all TiltedIsing.Impl.RG.DensityWardUVMarkHolomorphy
import Mathlib.Tactic

public section

open Filter Finset
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem wardTestedDensity_singleton_eq_calibratedPlaneWave
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L) (N : ℤ)
    (w : ℤˣ) (n : ℤ × ℤ) :
    let a (k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
    packet7C3WardTestedDensity D g L N w a =
      (packet7C3WardInitialDensity D g w)⁻¹ •
        gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
          (packet8UVPlaneWave L w (packet8UVTransfer D L n)) := by
  intro a
  let a₀ (k : ℤ × ℤ) := if k = n then ((L : ℂ)^2)⁻¹ * ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
  let d := packet7C3WardInitialDensity D g w
  have hArea : (L : ℂ)^2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')
  have hScale (k : ℤ × ℤ) : a k = (L : ℂ)^2 * a₀ k := by
    by_cases hk : k = n
    · simp only [a, a₀, hk, ite_true]
      rw [← mul_assoc, mul_inv_cancel₀ hArea, one_mul]
    · simp [a, a₀, hk]
  have hSum : packet7C3WardTestedDensity D g L N w a =
      ((L : ℂ)^2 / d) • packet7C3WardTestedDensity D 0 L N w a₀ := by
    simp only [packet7C3WardTestedDensity, packet7C3WardInitialDensity_zero, div_one, ← smul_smul,
      ← Finset.smul_sum, hScale, d]
  rw [hSum, wardTestedDensity_singleton_inverseArea D hL N w n,
    packet9UV_planeWaveInsertion_eq_densityMode D hL, smul_smul, smul_smul]
  congr 1
  simp only [d, div_eq_mul_inv]
  ring

private theorem wardUV_singleton_marginals_eq_calibratedTransfer
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L)
    (N : ℤ) (w₁ w₂ : ℤˣ) (n₁ n₂ : ℤ × ℤ) :
      let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
      let B := (packet7C3WardUVWeight D g L N w₁ w₂ (a n₁) (a n₂)).normalizedMarks
      B.1 = nativeUVCalibratedTransferInsertion D g w₁ L N n₁ ∧
      B.2.1 = nativeUVCalibratedTransferInsertion D g w₂ L N n₂ := by
    intro a B
    dsimp only [Packet7C3MarkedWeight.normalizedMarks, packet7C3WardUVWeight, a, B]
    rw [wardTestedDensity_singleton_eq_calibratedPlaneWave D g hL N w₁ n₁,
      wardTestedDensity_singleton_eq_calibratedPlaneWave D g hL N w₂ n₂]
    simp only [nativeUVCalibratedTransferInsertion, map_smul, mul_smul_comm,
      gmt20NativeLogInsertion, smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, smul_eq_mul]
    exact ⟨rfl, rfl⟩

private theorem wardUVMarkLimit_eq_of_coordinateLimits {m : ℕ}
    (A : ℤ → Alg m) (X : Alg m)
    (h : ∀ u, Tendsto (fun N : ℤ => (basis m).coord u (A N)) atTop (𝓝 ((basis m).coord u X))) :
    packet7C3UVMarkLimit A = X := by
  apply (basis m).repr.injective
  ext u
  exact (coord_wardUVMarkLimit A u).trans (h u).limUnder_eq

/-- Removing the UV cutoff at singleton transfers recovers each calibrated
native marked seed. The two labels may carry different transfers. -/
theorem wardAbsorbedMarks_singletons_eq_calibratedTransferSeeds
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L)
    (w₁ w₂ : ℤˣ) (n₁ n₂ : ℤ × ℤ) (X Y : Alg (irDim (packet7InitialRadius D) L))
    (hX : ∀ u, Tendsto (fun N : ℤ =>
      (basis _).coord u (nativeUVCalibratedTransferInsertion D g w₁ L N n₁))
      atTop (𝓝 ((basis _).coord u X)))
    (hY : ∀ u, Tendsto (fun N : ℤ =>
      (basis _).coord u (nativeUVCalibratedTransferInsertion D g w₂ L N n₂))
      atTop (𝓝 ((basis _).coord u Y))) :
    let a (n k : ℤ × ℤ) := if k = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
    let A := packet7C3WardAbsorbedMarks D g L w₁ w₂ (a n₁) (a n₂) 0
    A.1 = X ∧ A.2.1 = Y := by
  intro a A
  let B (N : ℤ) := (packet7C3WardUVWeight D g L N w₁ w₂ (a n₁) (a n₂)).normalizedMarks
  have hCut (N : ℤ) : (B N).1 = nativeUVCalibratedTransferInsertion D g w₁ L N n₁ ∧
      (B N).2.1 = nativeUVCalibratedTransferInsertion D g w₂ L N n₂ :=
    wardUV_singleton_marginals_eq_calibratedTransfer D g hL N w₁ w₂ n₁ n₂
  have hLeft : packet7C3UVMarkLimit (fun N => (B N).1) = X := by
    apply wardUVMarkLimit_eq_of_coordinateLimits
    intro u
    exact (hX u).congr fun N => congrArg ((basis _).coord u) (hCut N).1.symm
  have hRight : packet7C3UVMarkLimit (fun N => (B N).2.1) = Y := by
    apply wardUVMarkLimit_eq_of_coordinateLimits
    intro u
    exact (hY u).congr fun N => congrArg ((basis _).coord u) (hCut N).2.symm
  simpa only [A, packet7C3WardAbsorbedMarks, B] using And.intro hLeft hRight

end TiltedIsing.Impl.Reference.Packet7R1
