-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import TiltedIsing.Impl.RG.JetKernelCarry
import Mathlib.Tactic

/-! # Finiteness of the ordinary integrated output before trimming -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- A raw carry may still have low jets. Before Taylor subtraction
it has a bounded dyadic transport cost, including field normalization. -/
theorem JetKernel.rawCarry_normAt_halve_le
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
    (K.normalize ζ).normAt κ ρ (s / 2) ≤ ENNReal.ofReal 4 * K.normAt κ ρ s := by
  apply K.normAt_normalize_halve_le_of_factors ζ κ ρ s 4 hκ hs.le
  intro n a ⟨x, hx⟩
  have he : Even (n + 2) := by
    by_contra hn
    exact hx (K.support (n + 2) a (fun h => hn h.2.1) x)
  have hd : ((n + 2 : ℕ) : ℝ) / 2 = (((n + 2) / 2 : ℕ) : ℝ) := by
    obtain ⟨k, hk⟩ := he
    rw [hk, show (k + k) / 2 = k by omega]
    push_cast
    ring
  have hscalar :
      (s / 2) ^ ((n + 2 : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ ((n + 2) / 2)‖ *
        (1 / 2 : ℝ) ^ jetWordOrder a ≤ 4 * s ^ ((n + 2 : ℝ) / 2 - 2) := by
    have hd' : ((n : ℝ) + 2) / 2 = (((n + 2) / 2 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using hd
    rw [hd']
    calc
      _ ≤ (s / 2) ^ ((((n + 2) / 2 : ℕ) : ℝ) - 2) *
            (96 / 95 : ℝ) ^ ((n + 2) / 2) * (1 / 2 : ℝ) ^ jetWordOrder a := by
        gcongr
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (jetCarry_inverse_norm_le ζ hζ) _
      _ = _ := jetCarry_scale_identity s hs ((n + 2) / 2) (jetWordOrder a)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs.le _)
        calc
          4 * (1 / 2 : ℝ) ^ jetWordOrder a * (48 / 95 : ℝ) ^ ((n + 2) / 2) ≤
              4 * 1 * 1 := by
            gcongr <;> exact pow_le_one₀ (by norm_num) (by norm_num)
          _ = 4 := by ring
  rw [← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul
      (mul_nonneg (pow_nonneg hρ _) (Real.rpow_nonneg (half_pos hs).le _)),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_left hscalar (pow_nonneg hρ (n + 2))

/-- The carry, the contracted one-input term and the higher cumulants
each have finite outgoing norm before localization. This also applies
to the raw incoming representative (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem sourceRGGaussianStep_normalize_finiteAt_of_shellControl
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ x : ℝ} (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (shells j)) κ
      (infraredScale D.shell j) c₁ cΓ)
    (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (K : JetKernel D.shell.p) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hK : K.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x) :
    ((sourceRGGaussianStep D shells j K).normalize ζ).FiniteAt κ ρ
      (infraredScale D.shell (j + 1)) := by
  let s := infraredScale D.shell j
  let G := sourceRGIntegration D shells
  have hA : G.OneStepEstimate j κ ρ s c₁ cΓ jetKernelOneStepSelfConstant (1 / 96) ζ :=
    S.oneStepEstimate ρ (1 / 96) ζ hρ le_rfl
  have hs : 0 < s := S.scale_pos
  have hcarry : (K.normalize ζ).FiniteAt κ ρ (s / 2) :=
    (K.rawCarry_normAt_halve_le S.kappa_nonneg hρ.le hs ζ hζ).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK.trans_lt ENNReal.ofReal_lt_top))
  have hpre := G.selfPart_pretrimNorm_le_of_oneStepNormEstimate j κ ρ s c₁ cΓ
    jetKernelOneStepSelfConstant (1 / 96) ζ hA hζ hreserve K
  have hself : ((G.selfPart j K).normalize ζ).FiniteAt κ ρ (s / 2) :=
    JetKernel.finiteAt_half_of_pretrimNorm_lt_top S.kappa_nonneg hs.le
      (hpre.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK.trans_lt ENNReal.ofReal_lt_top)))
  have hbranch := G.branchingPart_quadratic_bound_of_oneStepNormEstimate j κ ρ s c₁ cΓ
    jetKernelOneStepSelfConstant (1 / 96) ζ hA hζ hreserve K x hx hK
    (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
  have hbranchF : ((G.branchingPart j K).normalize ζ).FiniteAt κ ρ (s / 2) :=
    JetKernel.finiteAt_half_of_pretrimNorm_lt_top S.kappa_nonneg hs.le
      (hbranch.trans_lt ENNReal.ofReal_lt_top)
  rw [infraredScale_succ]
  change (((K.add (G.selfPart j K)).add (G.branchingPart j K)).normalize ζ).FiniteAt
    κ ρ (s / 2)
  rw [JetKernel.normalize_add, JetKernel.normalize_add]
  exact (hcarry.add hself (half_pos hs).le).add hbranchF (half_pos hs).le

end TiltedIsing.Impl.RG
