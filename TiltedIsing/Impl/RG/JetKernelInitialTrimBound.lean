-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelInitialTrimAssembly
import Mathlib.Tactic

/-! # The initial constant three for the diameter moment norm

 This theorem estimates the actual
trimming map at the same scale, with a sampling-row constant fixed
before the scale, degree and interaction.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Same-scale trimming bound with literal constant `3 cS` and the
source nonroot factorial. The minimum-tree weight comparison is separate. -/
theorem JetKernel.trim_initialMomentNorm_le :
    ∃ cS c : ℝ, 1 ≤ cS ∧ 0 < c ∧ ∀ κ : ℝ, 0 ≤ κ → κ ≤ c →
      ∀ (D : InfraredShellData) (k : ℕ), JetSamplingKernel.Valid D k →
        ∀ (ρ : ℝ) (p : Fin 2 → ℝ × ℝ) (K : JetKernel p),
          (K.trim D k).normAt κ ρ (infraredScale D k) ≤
            ENNReal.ofReal (3 * cS) * K.initialMomentNorm κ ρ (infraredScale D k) := by
  obtain ⟨CQ, cQ, hCQ, hcQ, hQ⟩ := JetKernel.quadraticTrimCoefficient_initial_mass_le
  obtain ⟨CF, cF, hCF, hcF, hF⟩ := JetKernel.quarticTrimCoefficient_initial_mass_le
  let cS := max 1 (max CQ CF)
  have hcS : 1 ≤ cS := le_max_left _ _
  have hQcS : CQ ≤ cS := (le_max_left CQ CF).trans (le_max_right _ _)
  have hFcS : CF ≤ cS := (le_max_right CQ CF).trans (le_max_right _ _)
  refine ⟨cS, min cQ cF, hcS, lt_min hcQ hcF, ?_⟩
  intro κ hκ hκc D k hd ρ p K
  have hs : 0 ≤ infraredScale D k := (div_pos D.dStar.property (by positivity)).le
  have hconst : (1 : ENNReal) ≤ 6 * ENNReal.ofReal cS := by
    have hh : (1 : ENNReal) ≤ ENNReal.ofReal cS := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hcS
    exact (by norm_num : (1 : ENNReal) ≤ 6).trans (by simpa using mul_le_mul_right hh 6)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num only [ENNReal.ofReal_ofNat]
  apply K.trim_initialMomentNorm_bound_of_coefficientMass_bounds D k κ ρ _ hs
    (ENNReal.ofReal cS) hconst
  · have hh := hQ κ hκ (hκc.trans (min_le_left _ _)) D k hd p K
    apply hh.trans
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num only [ENNReal.ofReal_ofNat]
    exact mul_le_mul (mul_le_mul_right (ENNReal.ofReal_le_ofReal hQcS) 6)
      (K.quadraticTrim_initial_inputMass_le κ (infraredScale D k)) bot_le bot_le
  · have hh := hF κ hκ (hκc.trans (min_le_right _ _)) D k hd p K
    apply hh.trans
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num only [ENNReal.ofReal_ofNat]
    exact mul_le_mul (mul_le_mul_right (ENNReal.ofReal_le_ofReal hFcS) 6)
      (K.quarticTrim_initial_inputMass_le κ (infraredScale D k)) bot_le bot_le

end TiltedIsing.Impl.RG
