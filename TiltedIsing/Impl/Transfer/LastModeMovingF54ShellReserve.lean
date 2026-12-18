-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
public import TiltedIsing.Impl.RG.JetKernelFlowStatements
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Compatibility of the degree weight with the physical shell cost -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The degree weight can be used for the sampled shell with the
extra occurrence reserve once the bulk Gram constant dominates the
physical quotient cost. The slightly smaller normalization interval
leaves room for the factor (5/4) in the degree tail
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_sampledShell_degreeReserve_of_f54
    (C : JetFlowConstants) {cGram : ℝ} (hGram : cGram ≤ C.cΓ)
    (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 192) :
    (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 ∧
      (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) +
        4 * ((5 / 4 : ℝ) * (Real.sqrt cGram / C.ρ)) ≤ 1 := by
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hreverse := norm_sub_norm_le (1 : ℂ) ζ
  rw [norm_one, norm_sub_rev] at hreverse
  have hnorm : (100 / 71 : ℝ) ^ 2 ≤ 2 * ‖ζ‖ := by
    linarith only [hreverse, hζ]
  have hsqrt : (100 / 71 : ℝ) ≤ Real.sqrt (2 * ‖ζ‖) := by
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100 / 71)] using
      Real.sqrt_le_sqrt hnorm
  have hinv : 1 / Real.sqrt (2 * ‖ζ‖) ≤ (71 / 100 : ℝ) := by
    apply (div_le_iff₀ ((by norm_num : (0 : ℝ) < 100 / 71).trans_le hsqrt)).mpr
    linarith only [hsqrt]
  have hcost : Real.sqrt cGram / C.ρ ≤ Real.sqrt C.cΓ / C.ρ :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hGram) hρ.le
  have hbase := jetSharp_normalization_reserve ζ (hζ.trans (by norm_num))
  exact ⟨by linarith only [hbase, C.gram_reserve],
    by linarith only [hinv, hcost, C.gram_reserve]⟩

/-- Increase only the Gram constant of the planar shell to the value
used to choose the degree weight. The inflated bound
uses the original Gram vectors and weighted line estimate (the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem lastMode_sourceShellBounds_raiseGram
    {D : AdaptedInfraredCutoffData} {j : ℕ} {κ c₁ cΓ cGram : ℝ}
    {g : Fin 2 → (ℝ × ℝ) → ℂ} (hcost : cΓ ≤ cGram)
    (hg : SourceRGShellBounds D j κ c₁ cΓ g) :
    SourceRGShellBounds D j κ c₁ cGram g := by
  obtain ⟨⟨hsupport, ⟨S⟩⟩, hsmooth⟩ := hg
  refine ⟨⟨hsupport, ⟨{
    S with
    gram_pos := S.gram_pos.trans_le hcost
    left_bound := fun l => (S.left_bound l).trans ?_
    right_bound := fun l => (S.right_bound l).trans ?_
  }⟩⟩, hsmooth⟩
  all_goals
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcost S.scale_pos.le))
      (pow_nonneg S.scale_pos.le _)

end TiltedIsing.Impl.Transfer
