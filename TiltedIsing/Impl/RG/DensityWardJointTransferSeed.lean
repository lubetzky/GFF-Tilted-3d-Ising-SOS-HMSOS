-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJointSelectedSeed
public import TiltedIsing.Impl.Reference.C3WardAbsorbed
import TiltedIsing.Impl.RG.DensityTransferUVJointRawLog
import TiltedIsing.Impl.Reference.C3WardFreeCalibration
import all TiltedIsing.Impl.RG.DensityWardUVMarkHolomorphy
import Mathlib.Tactic

public section

open Filter Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock

/-- For singleton transfers the Ward mixed mark is the centered raw
joint coefficient with the two actual initial density calibrations. -/
theorem wardUV_normalizedJoint_eq_nativeUVJointCentered
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L) (N : ℤ)
    (w₁ w₂ : ℤˣ) (n₁ n₂ : ℤ × ℤ) :
    let a (n p : ℤ × ℤ) :=
      if p = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
    let u w := (L : ℂ)^2 * (packet7C3WardInitialDensity D g w)⁻¹
    let k := u w₁ * u w₂
    let H := nativeUVJointDensityMode D g L N w₁ w₂ n₁ n₂
    (packet7C3WardUVWeight D g L N w₁ w₂ (a n₁) (a n₂)).normalizedMarks.2.2 =
      k • (H - algebraMap ℂ _ (scalarPart H)) := by
  intro a u k H
  let a₀ (n p : ℤ × ℤ) :=
    if p = n then ((L : ℂ)^2)⁻¹ * ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
  have hCal (w : ℤˣ) (n : ℤ × ℤ) :
      packet7C3WardTestedDensity D g L N w (a n) =
        u w • packet7C3WardTestedDensity D 0 L N w (a₀ n) := by
    have ha (p : ℤ × ℤ) : a n p = (L : ℂ)^2 * a₀ n p := by
      by_cases hn : p = n
      · simp only [a, a₀, hn, ite_true]
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')), one_mul]
      · simp only [a, a₀, hn, ite_false, mul_zero]
    have hSum :
        (∑ p ∈ packet7C3WardTransferSet L N, a n p • packet7C3WardDensityMode D L N w p) =
          (L : ℂ)^2 • ∑ p ∈ packet7C3WardTransferSet L N,
            a₀ n p • packet7C3WardDensityMode D L N w p := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [smul_smul, ha]
    unfold packet7C3WardTestedDensity u
    rw [hSum, packet7C3WardInitialDensity_zero, div_one, smul_smul, smul_smul,
      div_eq_mul_inv, mul_assoc]
  let W := packet7C3WardUVWeight D g L N w₁ w₂ (a n₁) (a n₂)
  let V := nativeUVRawWeight D g L N w₁ w₂ (a₀ n₁) (a₀ n₂)
  have hW : W = ⟨V.ordinary, u w₁ • V.left, u w₂ • V.right, k • V.mixed⟩ := by
    simp only [W, V, packet7C3WardUVWeight, nativeUVRawWeight, hCal, k, u,
      map_smul, mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [mul_comm (u w₂) (u w₁)]
  have hMixed : W.mixedLog = k • V.mixedLog := by
    rw [hW]
    have he (x y z : ℂ) : y*z*(x*z) = (x*y)*(z*z) := by ring
    simp only [Packet7C3MarkedWeight.mixedLog, mul_smul_comm, smul_mul_assoc, smul_sub,
      smul_smul, k, he]
  have hRead : H = V.mixedLog := nativeUVJointDensityMode_eq_rawMixedLog D g hL N w₁ w₂ n₁ n₂
  change W.mixedLog - algebraMap ℂ _ (scalarPart W.mixedLog) = _
  rw [hMixed, hRead]
  simp only [map_smul, smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, smul_eq_mul]

/-- The actual opposite-transfer joint UV limit on the selected chart
uses the centered signed native seed at that pair of transfers. -/
theorem selectedWardUV_oppositeTransfer_jointCutoffLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ r > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ g ∈ ball (0 : ℂ) r, ∀ w₁ w₂ : ℤˣ, ∀ᶠ L : ℝ in atTop,
        ∃ H : (ℤ × ℤ) → Alg (irDim c L), ∀ n,
          let a (n p : ℤ × ℤ) :=
            if p = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
          let u w := (L : ℂ)^2 * (packet7C3WardInitialDensity D g w)⁻¹
          let k := u w₁ * u w₂
          scalarPart (H n) = 0 ∧ parityMap _ (H n) = H n ∧
            (∀ u, Tendsto (fun N : ℤ =>
              let mode := nativeUVJointDensityMode D g L N w₁ w₂ (-n) n
              (basis _).coord u (mode - algebraMap ℂ _ (scalarPart mode)))
              atTop (𝓝 ((basis _).coord u (H n)))) ∧
            (packet7C3WardAbsorbedMarks D g L w₁ w₂ (a (-n)) (a n) 0).2.2 = k • H n := by
  obtain ⟨r, hr, h⟩ := selectedNativeUVJointCentered_cutoffLimit P
  refine ⟨r, hr, ?_⟩
  intro i D c g hg w₁ w₂
  filter_upwards [h i g hg w₁ w₂, eventually_gt_atTop (0 : ℝ)] with L hL hLpos
  obtain ⟨H, hH⟩ := hL
  refine ⟨H, fun n => ?_⟩
  intro a u k
  obtain ⟨hScalar, hParity, hCoord⟩ := hH n
  refine ⟨hScalar, hParity, hCoord, ?_⟩
  apply (basis (irDim c L)).repr.injective
  ext u
  change (basis _).coord u (packet7C3UVMarkLimit (fun N =>
    (packet7C3WardUVWeight D g L N w₁ w₂ (a (-n)) (a n)).normalizedMarks.2.2)) =
    (basis _).coord u (k • H n)
  rw [coord_wardUVMarkLimit, map_smul, smul_eq_mul]
  apply Tendsto.limUnder_eq
  refine ((hCoord u).const_mul k).congr fun N => ?_
  rw [wardUV_normalizedJoint_eq_nativeUVJointCentered D g hLpos N w₁ w₂ (-n) n, map_smul]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
