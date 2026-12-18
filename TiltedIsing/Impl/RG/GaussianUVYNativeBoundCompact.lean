-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVYNativeDensity
import all TiltedIsing.Impl.RG.GaussianUVYNativeBound
import TiltedIsing.Impl.RG.GaussianUVYWeightComparison
import TiltedIsing.Impl.RG.GaussianUVYCutoffDepth
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedIterated
import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedCutoff
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import all TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import Mathlib.Tactic

/-! # Compact-width bounds for the native quadratic UV series -/

public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- A positive lower bound on the discriminant and a compact width interval
give one majorant radius and one bound for all charts in the interval. -/
theorem packet8UVYBoundAt_on_compact {lo hi d₀ : ℝ}
    (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ c γ C : ℝ, 0 < c ∧ 0 < γ ∧ 0 < C ∧
      ∀ D : AdaptedInfraredCutoffData, packet7InitialRadius D / 2 ∈ Icc lo hi →
        d₀ ≤ (packet7C3Parameters D).discriminant →
        Packet8UVYNativeCharacterReadout D → Packet8UVYBoundAt D c γ C := by
  let K := Icc lo hi
  have hpos : K ⊆ Ioi 0 := fun _ h => hlo.trans_le h.1
  obtain ⟨κ, hκ, γ, hγ, A, hA, H⟩ := nativeUVC3TopSmoothed_cutoff_on_compact
    K isCompact_Icc hpos ε hε hsmall
  let c := 2 * κ / Real.sqrt (Real.sqrt 2)
  have hc : 0 < c := by dsimp [c]; positivity
  let B := ENNReal.ofReal (4 / d₀) * A
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA
  refine ⟨c, d₀ * γ, B.toReal + 1, hc, mul_pos hd₀ hγ, by positivity, ?_⟩
  intro D hWidth hDisc hCharacter
  have hΔ : d₀ ≤ packet8UVDiscriminant D :=
    hDisc.trans_eq (packet7C3_discriminant_eq D)
  let s := packet8UVLengthUnit D
  have hsWidth : s ∈ K := by
    convert hWidth using 1
    unfold s packet8UVLengthUnit packet7InitialRadius
    ring
  have hs : 0 < s := hpos hsWidth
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
    K isCompact_Icc hpos 0 le_rfl
  have hv := (HP s hsWidth T hT hT₁).continuous
  have hcut := H s hsWidth T hT hT₁ unit t 0 j (Nat.zero_le _) χ
  have hzero (r : ℕ) : nativeUVC3TopSmoothed T s hT hs unit 0 r χ = 0 :=
    smoothed_unit_empty s T hT hs hv r χ
  simp only [hzero, sub_zero, pow_zero, mul_one] at hcut
  let I (r : ℕ) := ∫⁻ y, ENNReal.ofReal (referenceUV_edgeWeight κ ‖y‖)
    ∂(nativeUVC3TopSmoothed T s hT hs t j r χ).variation
  have hterm (r : ℕ) :
      ENNReal.ofReal (d₀ * γ)^r *
        packet8UVPairNorm D c L (packet8UVYkernel D r L N a b) ≤
        ENNReal.ofReal (4 / packet8UVDiscriminant D) * (ENNReal.ofReal γ^r * I r) := by
    obtain ⟨f, hf, hfi, hμ, hkernel⟩ :=
      packet8UVYkernel_ae_of_nativeCharacterReadout D hCharacter hL hT₁ N j r θ h₀ h₁.le hd a b
    have h := packet8UVPairNorm_le_of_nativeCellVariation D L κ c hc.le le_rfl
      _ f hf (2 * (packet8UVPhysicalOrderFactor D r 2 : ℂ)) hfi hkernel
    change _ ≤ _ * ∫⁻ y, ENNReal.ofReal (referenceUV_edgeWeight κ ‖y‖)
      ∂((volume.restrict (Metric.closedBall 0 (s*L/2))).withDensityᵥ f).variation at h
    rw [← hμ] at h
    have hRadius : ENNReal.ofReal (d₀ * γ) ≤
        ENNReal.ofReal (packet8UVDiscriminant D * γ) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hΔ hγ.le)
    apply (mul_le_mul' (pow_le_pow_left' hRadius r) h).trans_eq
    change _ * (_ * I r) = _
    rw [← mul_assoc, scaled_majorant_factor D γ hγ.le, mul_assoc]
  calc
    _ ≤ ∑' r, ENNReal.ofReal (4 / packet8UVDiscriminant D) * (ENNReal.ofReal γ^r * I r) :=
      ENNReal.tsum_le_tsum hterm
    _ ≤ B := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_left (by norm_num) hd₀ hΔ)) hcut
    _ ≤ ENNReal.ofReal (B.toReal + 1) := by
      calc
        B = ENNReal.ofReal B.toReal := (ENNReal.ofReal_toReal hB).symm
        _ ≤ ENNReal.ofReal (B.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

end TiltedIsing.Impl.RG.Weak51
