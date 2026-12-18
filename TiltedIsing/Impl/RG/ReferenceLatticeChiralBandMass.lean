-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandPosition
import TiltedIsing.Impl.RG.ReferenceLatticeUVPlanarMass
import TiltedIsing.Impl.RG.ReferenceLatticeUVShellIntervalReindex
import Mathlib.Analysis.SpecificLimits.Normed
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
import TiltedIsing.Impl.RG.ReferenceLatticeUVShellMeasurability
import Mathlib.Tactic

/-! # Cell masses for the high-band Schur estimate -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Translating the argument of a periodized nonnegative profile preserves its
cell mass. The formula uses physical Lebesgue measure on both sides. -/
theorem referenceLatticePeriod_lintegral_reflected_images_sub
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (f : (ℝ × ℝ) → ℝ≥0∞) (hf : Measurable f) (y : ℝ × ℝ) :
    (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      ∑' n : ℤ × ℤ, f (-(x - y) + referenceLatticePeriodHom B n)) = ∫⁻ x, f x := by
  calc
    _ = ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        ∑' n : ℤ × ℤ, f ((-x + referenceLatticePeriodHom B n) + y) := by
      apply lintegral_congr
      intro x
      apply tsum_congr
      intro n
      congr 1
      abel
    _ = ∫⁻ x, f (x + y) := referenceLatticePeriod_lintegral_reflected_images B hB
      (fun x => f (x + y)) (hf.comp (measurable_id.add measurable_const))
    _ = _ := (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) y).lintegral_comp hf

/-- Character inversion makes the spatial band odd. -/
theorem referenceLatticeChiralBandKernel_neg
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (N : ℕ) (M : ℤ) (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeChiralBandKernel χ B N M ω (-x) =
      -referenceLatticeChiralBandKernel χ B N M ω x := by
  classical
  unfold referenceLatticeChiralBandKernel
  simp_rw [referenceLatticeTorusShellImageKernel_neg, Finset.sum_neg_distrib]

/-- The geometric sum of inverse shell scales above (M) is bounded by
(2^{-M}) at every finite upper cutoff. -/
theorem referenceLatticeChiralBand_inverse_scale_sum_le (M N : ℕ) :
    (∑ h ∈ Finset.Icc ((M : ℤ) + 1) (N : ℤ), (2 : ℝ) ^ (-h)) ≤
      (2 : ℝ) ^ (-(M : ℤ)) := by
  by_cases hMN : M ≤ N
  · rw [referenceLattice_high_shell_sum_reindex M N hMN]
    have he (n : ℕ) :
        (2 : ℝ) ^ (-((n : ℤ) + M + 1)) =
          ((2 : ℝ) ^ (-(M : ℤ)) * (1 / 2)) * (1 / 2) ^ n := by
      rw [show -((n : ℤ) + M + 1) = -(M : ℤ) + -1 + -(n : ℤ) by omega,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        zpow_neg, zpow_natCast]
      norm_num
      rw [one_div, inv_pow]
    simp_rw [he, ← Finset.mul_sum]
    have hs : (∑ n ∈ Finset.range (N - M), (1 / 2 : ℝ) ^ n) ≤ 2 := by
      refine le_trans (Summable.sum_le_tsum _ (fun i _ => by positivity)
        (summable_geometric_of_norm_lt_one (by norm_num))) ?_
      rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
      norm_num
    calc
      _ ≤ ((2 : ℝ) ^ (-(M : ℤ)) * (1 / 2)) * 2 :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- The high-band column mass has the scale required by the Schur test.
It is uniform in the location of the source, chirality, period matrix and
upper cutoff. -/
theorem referenceLatticeChiralBandKernel_translated_mass_bound (χ : ReferenceLatticeProfile) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : Matrix (Fin 2) (Fin 2) ℝ, ∀ hB : B.det ≠ 0,
      ∀ N M : ℕ, ∀ ω : Bool, ∀ y : ℝ × ℝ,
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        ‖referenceLatticeChiralBandKernel χ B N M ω (x - y)‖ₑ) ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ (-(M : ℤ))) := by
  classical
  obtain ⟨C, hC, hmass⟩ := referenceLatticePlanarShell_mass_bound χ
  refine ⟨C, hC, ?_⟩
  intro B hB N M ω y
  let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
  let H := Finset.Icc ((M : ℤ) + 1) (N : ℤ)
  let K := fun h x => referenceLatticeTorusShellImageKernel χ B h ω (x - y)
  have hshell (h : ℤ) : (∫⁻ x in D, ‖K h x‖ₑ) ≤ ENNReal.ofReal (C * (2 : ℝ) ^ (-h)) := by
    let F := shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h ω)
    have hF : Measurable (fun x => ‖F x‖ₑ) :=
      (TiltedIsing.Impl.Reference.continuous_shellInverseFourierInterpolation
        (referenceLatticeShellProfilePropagator_contDiff χ h ω).continuous
        (referenceLatticeShellProfilePropagator_hasCompactSupport χ h ω)).enorm.measurable
    obtain ⟨hint, hb⟩ := hmass h ω
    change Integrable (fun x => ‖F x‖) at hint
    change (∫ x, ‖F x‖) ≤ _ at hb
    calc
      _ ≤ ∫⁻ x in D, ∑' n : ℤ × ℤ, ‖F (-(x - y) + referenceLatticePeriodHom B n)‖ₑ := by
        apply lintegral_mono
        intro x
        change ‖∑' n : ℤ × ℤ, referenceDensityTorusImageSign n *
          F (-(x - y) + referenceLatticePeriodHom B n)‖ₑ ≤ _
        refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun n => ?_)
        have hs : ‖referenceDensityTorusImageSign n‖ = 1 := by
          by_cases hn : Even (n.1 + n.2) <;> simp [referenceDensityTorusImageSign, hn]
        simp [← ofReal_norm, hs]
      _ = ∫⁻ x, ‖F x‖ₑ := referenceLatticePeriod_lintegral_reflected_images_sub B hB _ hF y
      _ = ENNReal.ofReal (∫ x, ‖F x‖) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => norm_nonneg _)]
        simp only [ofReal_norm]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hb
  change (∫⁻ x in D, ‖∑ h ∈ H, K h x‖ₑ) ≤ _
  calc
    _ ≤ ∫⁻ x in D, ∑ h ∈ H, ‖K h x‖ₑ := lintegral_mono fun x => enorm_sum_le _ _
    _ = ∑ h ∈ H, ∫⁻ x in D, ‖K h x‖ₑ := by
      apply lintegral_finsetSum
      intro h _
      exact ((referenceLatticeTorusShellImageKernel_continuous χ B hB h ω).comp
        (continuous_id.sub continuous_const)).enorm.measurable
    _ ≤ ∑ h ∈ H, ENNReal.ofReal (C * (2 : ℝ) ^ (-h)) := Finset.sum_le_sum fun h _ => hshell h
    _ = ENNReal.ofReal (C * ∑ h ∈ H, (2 : ℝ) ^ (-h)) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (referenceLatticeChiralBand_inverse_scale_sum_le M N) hC.le)

end TiltedIsing.Impl.RG
