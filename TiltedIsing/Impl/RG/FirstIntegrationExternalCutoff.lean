-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalKernels
public import TiltedIsing.Impl.RG.Packet
import Mathlib.Tactic

/-! # External cutoff acts as the identity on the slow Fourier space

Step 1 of the proof of Proposition 5.12 [`st:first-external`]. The two cutoff charts are chosen disjoint, and their
plateau covers the support of the slow multiplier.
-/

public section
namespace TiltedIsing.Impl.RG

/-- A single external chart is one on its plateau and zero outside its
support, in the physical momentum coordinates. -/
theorem firstIntegrationExternalChart_plateau {ζ : ℝ × ℝ → ℂ}
    (hζ : ∀ q, ‖q‖ ≤ 1 → ζ q = 1)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (d : ℝ) (hd : 0 < d) (p k : ℝ × ℝ) :
    (‖k-p‖ ≤ d → firstIntegrationRescaledSymbol ζ d 0 p k = 1) ∧
      (2*d < ‖k-p‖ → firstIntegrationRescaledSymbol ζ d 0 p k = 0) := by
  have hn : ‖d⁻¹ • (k-p)‖ = d⁻¹*‖k-p‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
  constructor
  · intro hk
    simp only [firstIntegrationRescaledSymbol,pow_zero,one_mul]
    apply hζ
    rw [hn]
    exact (inv_mul_le_iff₀ hd).mpr (by simpa using hk)
  · intro hk
    have hq : ζ (d⁻¹ • (k-p)) = 0 := by
      by_contra hne
      have hh := hs hne
      have hu : d⁻¹*‖k-p‖ ≤ 2 := by simpa [hn] using hh
      have := (inv_mul_le_iff₀ hd).mp hu
      linarith
    simp [firstIntegrationRescaledSymbol,hq]

/-- With separated Fermi charts the actual two-chart cutoff is exactly
one on either plateau. This justifies writing an ordinary slow field as
ζ_d ψ, rather than treating ζ_d as an unrelated multiplier. -/
theorem firstIntegrationExternalCutoffSymbol_one (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : ∀ q, ‖q‖ ≤ 1 → ζ q = 1)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (d : ℝ) (hd : 0 < d)
    (hsep : 3*d < ‖liquidRootPlus w-liquidRootMinus w‖)
    (k : ℝ × ℝ) (hk : ‖k-liquidRootPlus w‖ ≤ d ∨ ‖k-liquidRootMinus w‖ ≤ d) :
    firstIntegrationExternalCutoffSymbol w ζ d k = 1 := by
  obtain ⟨hp,hp₀⟩ := firstIntegrationExternalChart_plateau hζ hs d hd (liquidRootPlus w) k
  obtain ⟨hm,hm₀⟩ := firstIntegrationExternalChart_plateau hζ hs d hd (liquidRootMinus w) k
  have ht : ‖liquidRootPlus w-liquidRootMinus w‖ ≤
      ‖k-liquidRootPlus w‖+‖k-liquidRootMinus w‖ := by
    calc
      _ = ‖(liquidRootPlus w-k)+(k-liquidRootMinus w)‖ := by congr 1; abel
      _ ≤ ‖liquidRootPlus w-k‖+‖k-liquidRootMinus w‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev (liquidRootPlus w) k]
  rcases hk with hk | hk
  · have ho : 2*d < ‖k-liquidRootMinus w‖ := by linarith
    simp only [firstIntegrationExternalCutoffSymbol,hp hk,hm₀ ho,add_zero]
  · have ho : 2*d < ‖k-liquidRootPlus w‖ := by linarith
    simp only [firstIntegrationExternalCutoffSymbol,hp₀ ho,hm hk,zero_add]

/-- At twice the slow cutoff scale the external plateau covers the
entire actual support of χ_d. Thus external convolution leaves every
slow Fourier field unchanged (Step 1 of the proof of Proposition 5.12 [`st:first-external`]). -/
theorem firstIntegrationExternalCutoffSymbol_mul_chi (D : FirstIntegrationCutoff)
    {ζ : ℝ × ℝ → ℂ} (hζ : ∀ q, ‖q‖ ≤ 1 → ζ q = 1)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (hsep : 6*D.d.1 < ‖liquidRootPlus D.weights-liquidRootMinus D.weights‖)
    (k : ℝ × ℝ) :
    firstIntegrationExternalCutoffSymbol D.weights ζ (2*D.d.1) k*(D.chi k : ℂ) =
      (D.chi k : ℂ) := by
  by_cases hc : D.chi k = 0
  · simp [hc]
  · have hp := D.chi_support k hc
    have he := firstIntegrationExternalCutoffSymbol_one D.weights hζ hs (2*D.d.1)
      (mul_pos (by norm_num) D.d.2) (by linarith) k (by
        rcases hp with hp | hp
        · exact Or.inl ((momentumProductNorm_le _).trans hp)
        · exact Or.inr ((momentumProductNorm_le _).trans hp))
    rw [he,one_mul]

end TiltedIsing.Impl.RG
