-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartKineticGain
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopReadoutLimits
import TiltedIsing.Impl.Reference.GMT17NativePlaneReadoutChecks
import Mathlib.Tactic

/-! # The kinetic discrepancy at the generated second-shell ratio

The native top-shell limit supplies the smallness of the actual
incoming ratio at shell one. The estimate concerns the two
subtractions before the second Gaussian contraction.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped Topology

/-- The measured native top ratio is bounded by a single constant
times the physical plaquette parameter on a punctured interval. -/
theorem chartFirstGeneratedRatio_norm_le :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a : ℝ, 0 < |a| → |a| < r →
      ‖planeRatio (planeFastContribution 0 (planeBare a))‖ ≤ C * |a| := by
  let L := planeTopLinearRatioCoeff
  have hnear := planeTopNormalizedRatio_tendsto.eventually
    (Metric.ball_mem_nhds L (by norm_num : (0 : ℝ) < 1))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  refine ⟨min r 1, 64 * (1 + ‖L‖), lt_min hr zero_lt_one, by positivity, ?_⟩
  intro a ha har
  have har' := har.trans_le (min_le_left _ _)
  have ha1 := har.le.trans (min_le_right _ _)
  have hmem : a ∈ Metric.ball (0 : ℝ) r ∩ {0}ᶜ :=
    ⟨by simpa [Real.dist_eq] using har', abs_pos.mp ha⟩
  let z := planeRatio (planeFastContribution 0 (planeBare a))
  let b := (bareCoordinate a : ℂ)
  have hlim : ‖z / b - L‖ < 1 := by
    have hm := hb hmem
    change dist (z / b) L < 1 at hm
    rwa [dist_eq_norm] at hm
  have hz : ‖z / b‖ ≤ 1 + ‖L‖ := by
    calc
      _ = ‖(z / b - L) + L‖ := by rw [sub_add_cancel]
      _ ≤ ‖z / b - L‖ + ‖L‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hne : b ≠ 0 := by
    change (bareCoordinate a : ℂ) ≠ 0
    have he : Real.exp a - 1 ≠ 0 := by
      intro he
      apply (abs_pos.mp ha)
      apply Real.exp_injective
      rw [Real.exp_zero, sub_eq_zero.mp he]
    exact_mod_cast (show bareCoordinate a ≠ 0 from mul_ne_zero (by norm_num) he)
  have hb₁ : ‖b‖ ≤ 64 * |a| := by
    dsimp only [b]
    rw [Complex.norm_real, Real.norm_eq_abs, bareCoordinate, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 32)]
    linarith [Real.abs_exp_sub_one_le ha1]
  change ‖z‖ ≤ _
  calc
    _ = ‖z / b‖ * ‖b‖ := by rw [← norm_mul, div_mul_cancel₀ _ hne]
    _ ≤ (1 + ‖L‖) * (64 * |a|) := mul_le_mul hz hb₁ (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- On every sufficiently small nonzero native trajectory, the
second-shell kinetic discrepancy gains two powers of cell momentum
with a prefactor linear in the initial physical coupling. -/
theorem HasPlaneTrajectory.chartSecondKinetic_gain :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ a : ℝ, 0 < |a| → |a| < r →
      ∀ w : ℕ → ℝ, HasPlaneTrajectory a w →
        ∃ K : ℕ → PlaneKernel, K 0 = planeBare a ∧
          (∀ j, PlaneTrajectoryStep j K (K (j + 1)) (w j)) ∧
          ∀ (D : InfraredShellData) (ω : Fin 2) (q : ℝ × ℝ),
            let z := planeRatio (K 1)
            ‖(chartFoldedKinetic z).symbol 1 (jetQuadraticLabels ω) (fun _ => q) -
              ((chartCellCandidate D).kin 1 z).symbol 1 (jetQuadraticLabels ω) (fun _ => q)‖ ≤
              C * |a| * (|q.1| + |q.2|) ^ 2 := by
  obtain ⟨r, C, hr, hC, hratio⟩ := chartFirstGeneratedRatio_norm_le
  refine ⟨r, 4 * C, hr, by positivity, fun a ha har w hw => ?_⟩
  obtain ⟨K, hK, hstep⟩ := hw
  have hz := planeRatio_output_of_steps (hstep 0) (hstep 1)
  rw [planeGroupedFastContribution_top, hK] at hz
  refine ⟨K, hK, hstep, fun D ω q => ?_⟩
  dsimp only
  refine (chartFoldedKinetic_sub_centered_global_le D 1 ω (planeRatio (K 1)) q).trans ?_
  rw [hz, mul_assoc (4 : ℝ) C |a|]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hratio a ha har) (by norm_num)) (sq_nonneg _)

end TiltedIsing.Impl.Reference.GMT17Native
