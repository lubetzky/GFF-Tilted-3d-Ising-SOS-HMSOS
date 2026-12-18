-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
public import TiltedIsing.Impl.RG.JetKernelTaylorRow

import Mathlib.Tactic

/-! # Uniform real-offset row masses at the physical scale -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory
open scoped ENNReal

/-- The integrated sample has a weighted lattice mass with constants
chosen before the adapted chart and shell. The position weight uses the
engineering scale, including when the sampling radius is enlarged. -/
theorem physicalT3_f54TaylorSampling_output_mass_le :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (D : AdaptedInfraredCutoffData) (k : ℕ)
      {κ : ℝ}, 0 ≤ κ → κ ≤ c → ∀ {n : ℕ}
      (x : RGAnchoredPositionTuple n) (j : Fin (n + 1)) (r : ℕ),
      letI : JetSamplingKernel := jetF54SamplingKernel D
      let s := infraredScale D.shell k
      (∑' y : ℤ × ℤ,
        ENNReal.ofReal (jetPositionWeight κ s (jetTaylorOutput x j y)) *
          ‖jetTaylorSampling D.shell k r (x.val j) y‖ₑ) ≤
        ENNReal.ofReal (C * jetPositionWeight κ s x.val) := by
  obtain ⟨C, c, hC, hc, hrow⟩ := jetCircularSampling_row_bound
  refine ⟨C, c, hC, hc, ?_⟩
  intro D k κ hκ hκc n x j r
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let s := infraredScale D.shell k
  let d := jetEnlargedSamplingRadius D k
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hsd : s ≤ d := by
    calc
      s ≤ 2 * s := by linarith
      _ ≤ max 1 ‖jetAdaptedMomentumInverse D‖ * (2 * s) := by
        exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have hd : d ≤ Real.pi / 2 := by
    linarith [(jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k).2]
  let W := jetPositionWeight κ s x.val
  have hW : 0 ≤ W := (Real.exp_pos _).le
  let w (y : ℤ × ℤ) := ENNReal.ofReal (jetPositionWeight κ s (jetTaylorOutput x j y))
  let J (y : ℤ × ℤ) (t : ℝ) :=
    JetSamplingKernel.kernel D.shell k
      (t • rgIntegerDisplacement (x.val j) - rgIntegerDisplacement y)
  let F (y : ℤ × ℤ) (t : ℝ) := ((1 - t) ^ (r - 1) : ℝ) • J y t
  have hF (y : ℤ × ℤ) : Continuous (F y) :=
    (by fun_prop : Continuous (fun t : ℝ => (1 - t) ^ (r - 1))).smul
      ((JetSamplingKernel.continuous D.shell k).comp (by fun_prop))
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      (∑' y : ℤ × ℤ, w y * ‖F y t‖ₑ) ≤ ENNReal.ofReal (C * W) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hpow : |(1 - t) ^ (r - 1)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
      exact pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1])
    let v := t • rgIntegerDisplacement (x.val j)
    let a (y : ℤ × ℤ) := ENNReal.ofReal (Real.exp (κ * Real.sqrt
      (s * ‖v - rgIntegerDisplacement y‖)))
    calc
      _ ≤ ENNReal.ofReal W * ∑' y : ℤ × ℤ, ‖J y t‖ₑ * a y := by
        rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro y
        have hn : ‖F y t‖ₑ ≤ ‖J y t‖ₑ := by
          simp only [F, ← ofReal_norm, norm_smul, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (norm_nonneg _) hpow)
        have hw : w y ≤ ENNReal.ofReal W * a y := by
          rw [← ENNReal.ofReal_mul hW]
          exact ENNReal.ofReal_le_ofReal (jetTaylorOutput_weight_le x j y t κ s ht.1.le ht.2 hκ hs.le)
        exact (mul_le_mul' hw hn).trans_eq (by ac_rfl)
      _ ≤ ENNReal.ofReal W * ENNReal.ofReal C := by
        apply mul_le_mul_right
        exact hrow s d hs.le hsd (hs.trans_le hsd) hd κ hκ hκc v
      _ = _ := by rw [← ENNReal.ofReal_mul hW, mul_comm]
  have hi := jetWeightedIntegralRow_const_bound
    (volume.restrict (Set.Ioc (0 : ℝ) 1)) F
    (fun y => (hF y).aestronglyMeasurable) w (ENNReal.ofReal (C * W)) hbound
  have he (y : ℤ × ℤ) :
      (∫ t, F y t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) =
        jetTaylorSampling D.shell k r (x.val j) y := by
    rw [jetTaylorSampling, intervalIntegral.integral_of_le (by norm_num)]
  simpa only [he, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.ofReal_one, mul_one] using hi

end TiltedIsing.Impl.RG.Packet3

