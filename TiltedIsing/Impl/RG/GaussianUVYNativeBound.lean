-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYNativeDensity
import TiltedIsing.Impl.RG.GaussianUVYWeightComparison
import TiltedIsing.Impl.RG.GaussianUVYCutoffDepth
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedIterated
import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedCutoff
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import all TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import Mathlib.Tactic

/-! # Transfer of the native smoothed majorant -/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- The discriminant conversion cancels the order-dependent factor in the
majorant when the physical coupling radius is scaled by the discriminant. -/
private theorem scaled_majorant_factor (D : AdaptedInfraredCutoffData)
    (γ : ℝ) (hγ : 0 ≤ γ) (r : ℕ) :
    ENNReal.ofReal (packet8UVDiscriminant D * γ)^r *
      (2 * ‖2 * (packet8UVPhysicalOrderFactor D r 2 : ℂ)‖ₑ) =
      ENNReal.ofReal (4 / packet8UVDiscriminant D) * ENNReal.ofReal γ ^ r := by
  let Δ := packet8UVDiscriminant D
  have hΔ : 0 < Δ := packet8UVDiscriminant_pos D
  have hfactor : packet8UVPhysicalOrderFactor D r 2 = (Δ ^ r)⁻¹ * Δ⁻¹ := by
    unfold packet8UVPhysicalOrderFactor
    change Δ ^ (-(r : ℝ) - (2 : ℕ) / 2) = _
    rw [show -(r : ℝ) - (2 : ℕ) / 2 = -(r : ℝ) + -1 by norm_num <;> ring, Real.rpow_add hΔ]
    simp [Real.rpow_neg hΔ.le]
  rw [hfactor]
  have hpos : 0 ≤ (Δ ^ r)⁻¹ * Δ⁻¹ := by positivity
  have hnorm : ‖2 * (((Δ ^ r)⁻¹ * Δ⁻¹ : ℝ) : ℂ)‖ₑ =
      ENNReal.ofReal (2 * ((Δ ^ r)⁻¹ * Δ⁻¹)) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← ofReal_norm,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hnorm]
  have hreal : (Δ * γ)^r * (2 * (2 * ((Δ ^ r)⁻¹ * Δ⁻¹))) = (4 / Δ) * γ^r := by
    rw [mul_pow]
    field_simp [hΔ.ne']
    <;> ring
  rw [← ENNReal.ofReal_pow (mul_nonneg hΔ.le hγ) r, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hΔ.le hγ) _), hreal,
    ENNReal.ofReal_mul (by positivity : 0 ≤ 4 / Δ), ENNReal.ofReal_pow hγ r]

/-- The native one-Gaussian cutoff estimate supplies the majorant
after comparing with the empty unit top at depth zero. -/
theorem packet8UVYBoundAt_of_nativeCharacterReadout
    (D : AdaptedInfraredCutoffData) (hCharacter : Packet8UVYNativeCharacterReadout D) :
    ∃ c γ C : ℝ, 0 < c ∧ 0 < γ ∧ 0 < C ∧ Packet8UVYBoundAt D c γ C := by
  let s := packet8UVLengthUnit D
  have hs : 0 < s := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hpos : ({s} : Set ℝ) ⊆ Ioi 0 := by simpa using hs
  let ε : ℝ := 1 / (64 * Real.sqrt 1000)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    dsimp [ε]
    have hroot : (Real.sqrt 1000) ≠ 0 := by positivity
    apply le_of_eq
    field_simp
  obtain ⟨κ, hκ, γ, hγ, A, hA, H⟩ := nativeUVC3TopSmoothed_cutoff_on_compact
    {s} isCompact_singleton hpos ε hε hsmall
  let c := 2 * κ / Real.sqrt (Real.sqrt 2)
  have hc : 0 < c := by dsimp [c]; positivity
  let B := ENNReal.ofReal (4 / packet8UVDiscriminant D) * A
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA
  refine ⟨c, packet8UVDiscriminant D * γ, B.toReal + 1, hc,
    mul_pos (packet8UVDiscriminant_pos D) hγ, by positivity, ?_⟩
  intro L hside N hN a b
  let T := s * L
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) hside
  have hL : 0 < L := pos_of_mul_pos_right hT hs.le
  have hT₁ : 1 ≤ T := le_trans (by norm_num) hside
  letI : Fact (0 < T) := ⟨hT⟩
  let χ : Fin 2 → Bool := ![decide (a = 1), decide (b = 1)]
  obtain ⟨j, θ, h₀, h₁, hd⟩ := packet8UV_exists_cutoffDepth D N hN
  let t := packet8GaussianUVFractionalTopDilation θ h₀ h₁.le
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  obtain ⟨_, _, _, _, _, _, HP⟩ := nativeUVTorusPotential_uniformBounds_on_compact
    {s} isCompact_singleton hpos 0 le_rfl
  have hv := (HP s (mem_singleton s) T hT hT₁).continuous
  have hcut := H s (mem_singleton s) T hT hT₁ unit t 0 j (Nat.zero_le _) χ
  have hzero (r : ℕ) : nativeUVC3TopSmoothed T s hT hs unit 0 r χ = 0 :=
    smoothed_unit_empty s T hT hs hv r χ
  simp only [hzero, sub_zero, pow_zero, mul_one] at hcut
  let I (r : ℕ) := ∫⁻ y, ENNReal.ofReal (referenceUV_edgeWeight κ ‖y‖)
    ∂(nativeUVC3TopSmoothed T s hT hs t j r χ).variation
  have hterm (r : ℕ) :
      ENNReal.ofReal (packet8UVDiscriminant D * γ)^r *
        packet8UVPairNorm D c L (packet8UVYkernel D r L N a b) ≤
        ENNReal.ofReal (4 / packet8UVDiscriminant D) * (ENNReal.ofReal γ^r * I r) := by
    obtain ⟨f, hf, hfi, hμ, hkernel⟩ :=
      packet8UVYkernel_ae_of_nativeCharacterReadout D hCharacter hL hT₁ N j r θ h₀ h₁.le hd a b
    have h := packet8UVPairNorm_le_of_nativeCellVariation D L κ c hc.le le_rfl
      _ f hf (2 * (packet8UVPhysicalOrderFactor D r 2 : ℂ)) hfi hkernel
    change _ ≤ _ * ∫⁻ y, ENNReal.ofReal (referenceUV_edgeWeight κ ‖y‖)
      ∂((volume.restrict (Metric.closedBall 0 (s*L/2))).withDensityᵥ f).variation at h
    rw [← hμ] at h
    apply (mul_le_mul' le_rfl h).trans_eq
    change _ * (_ * I r) = _
    rw [← mul_assoc, scaled_majorant_factor D γ hγ.le, mul_assoc]
  calc
    _ ≤ ∑' r, ENNReal.ofReal (4 / packet8UVDiscriminant D) * (ENNReal.ofReal γ^r * I r) :=
      ENNReal.tsum_le_tsum hterm
    _ ≤ B := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul' le_rfl hcut
    _ ≤ ENNReal.ofReal (B.toReal + 1) := by
      calc
        B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB).symm
        _ ≤ ENNReal.ofReal (B.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

