-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSampling
import TiltedIsing.Impl.RG.RenormalizedTreeRealShiftShell
import Mathlib.Tactic

/-! # Uniform weighted cost of the enlarged sampling rows -/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Continuous Gevrey decay of the sampling kernel, uniformly in scale. -/
theorem jetCircularSampling_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (d : ℝ), 0 < d → ∀ (x : ℝ × ℝ),
      ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d) x‖ ≤
        C * d ^ 2 *
          Real.exp (-c * Real.sqrt (d * momentumNorm x)) := by
  let f : ℝ × ℝ → ℂ := fun q => infraredExternalCutoffProfile q
  obtain ⟨hsm, A, B, hA, hB, hjet⟩ :=
    isGevreyTwo_ofReal infraredExternalCutoffProfile_gevreyTwo
  have hj (i : Unit) (q : ℝ × ℝ) (a b : ℕ) :
      ‖shellMultiPartial f (a, b) q‖ ≤ A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 :=
    (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hsm.contDiffOn q
      (Set.mem_univ q) a b).trans (hjet (a + b) q)
  obtain ⟨C, c, hC, hc, hb⟩ := firstIntegrationRescaledSymbol_decay
    (fun _ : Unit => f) (fun _ => hsm) (fun _ => infraredExternalCutoffProfile_support) hA hB hj
  refine ⟨C, c, hC, hc, ?_⟩
  intro d hs x
  have he : firstIntegrationRescaledSymbol f d 0 0 =
      jetCircularSamplingCutoff d := by
    funext q
    simp only [firstIntegrationRescaledSymbol, pow_zero, one_mul, sub_zero,
      jetCircularSamplingCutoff, f]
  have hh := hb () d hs 0 0 x
  rw [he] at hh
  simpa only [zero_add] using hh

/-- The weighted L1 cost of a sampling kernel is uniform over ALL real
translations, including translations depending on Taylor parameters. -/
theorem jetCircularSampling_realOffset_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (d : ℝ),
      0 < d → d ≤ Real.pi / 2 → ∀ κ : ℝ, κ ≤ c → ∀ v : ℝ × ℝ,
      Summable (fun x : ℤ × ℤ =>
        ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
          (((x.1 : ℝ), (x.2 : ℝ)) + v)‖ *
          Real.exp (κ * Real.sqrt (d *
            momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)))) ∧
      (∑' x : ℤ × ℤ,
        ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
          (((x.1 : ℝ), (x.2 : ℝ)) + v)‖ *
          Real.exp (κ * Real.sqrt (d *
            momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)))) ≤ C := by
  obtain ⟨A, a, hA, ha, hb⟩ := jetCircularSampling_decay
  obtain ⟨B, hB, hsum⟩ := renormalizedRealShift_decay_sum (a / 2) (Real.pi / 2) (by positivity) (by positivity)
  refine ⟨A * B, a / 2, mul_pos hA hB, by positivity, ?_⟩
  intro d hd0 hd κ hκ v
  let row := fun x : ℤ × ℤ =>
    ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
      (((x.1 : ℝ), (x.2 : ℝ)) + v)‖ *
      Real.exp (κ * Real.sqrt (d * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)))
  have hpoint (x : ℤ × ℤ) : row x ≤ (A * d ^ 2) *
      Real.exp (-(a / 2) * Real.sqrt (d * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v))) := by
    let r := Real.sqrt (d * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v))
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    calc
      row x ≤ (A * d ^ 2 * Real.exp (-a * r)) * Real.exp (κ * r) :=
        mul_le_mul_of_nonneg_right (hb d hd0 _) (Real.exp_pos _).le
      _ = (A * d ^ 2) * Real.exp ((-a + κ) * r) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  have hmajor := ((hsum d hd0 hd v).1).mul_left (A * d ^ 2)
  have hr := hmajor.of_nonneg_of_le (fun x => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hpoint
  refine ⟨hr, (hr.tsum_le_tsum hpoint hmajor).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ (A * d ^ 2) * (B / d ^ 2) :=
      mul_le_mul_of_nonneg_left (hsum d hd0 hd v).2 (by positivity)
    _ = A * B := by field_simp

/-- The actual sampling rows `z-y`, weighted in the diameter's product
norm and at the original shell scale, have a uniform extended mass. -/
theorem jetCircularSampling_row_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (s d : ℝ),
      0 ≤ s → s ≤ d → 0 < d → d ≤ Real.pi / 2 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ c → ∀ z : ℝ × ℝ,
      (∑' y : ℤ × ℤ,
        ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
          (z - rgIntegerDisplacement y)‖ₑ *
          ENNReal.ofReal (Real.exp (κ * Real.sqrt
            (s * ‖z - rgIntegerDisplacement y‖)))) ≤
        ENNReal.ofReal C := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetCircularSampling_realOffset_bound
  refine ⟨C, c, hC, hc, ?_⟩
  intro s d hs hsd hd0 hd κ hκ hκc z
  let row := fun y : ℤ × ℤ =>
    ‖shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
      (rgIntegerDisplacement y + z)‖ *
      Real.exp (κ * Real.sqrt (d *
        momentumNorm (rgIntegerDisplacement y + z)))
  have hr := hb d hd0 hd κ hκc z
  have he (y : ℤ × ℤ) : z - rgIntegerDisplacement (-y) =
      rgIntegerDisplacement y + z := by
    ext <;> simp [rgIntegerDisplacement] <;> ring
  rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  calc
    _ ≤ ∑' y : ℤ × ℤ, ENNReal.ofReal (row y) := by
      apply ENNReal.tsum_le_tsum
      intro y
      simp only [show (Equiv.neg (ℤ × ℤ)) y = -y from rfl, he]
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      dsimp only [row]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hκ
      apply Real.sqrt_le_sqrt
      exact (mul_le_mul_of_nonneg_left (momentumProductNorm_le _) hs).trans
        (mul_le_mul_of_nonneg_right hsd
          ((norm_nonneg _).trans (momentumProductNorm_le _)))
    _ = ENNReal.ofReal (∑' y, row y) :=
      (ENNReal.ofReal_tsum_of_nonneg
        (fun y => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hr.1).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hr.2

/-- The weighted row hypothesis for the enlarged circular kernel.
The constants are common to all adaptation matrices and shell scales
satisfying the two chart margins. The weight uses the original scale. -/
theorem jetEnlargedSampling_row_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : AdaptedInfraredCutoffData) (k : ℕ),
      ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ c → ∀ z : ℝ × ℝ,
        (∑' y : ℤ × ℤ,
          ‖shellInverseFourierInterpolation
            (jetCircularSamplingCutoff (jetEnlargedSamplingRadius D k))
            (z - rgIntegerDisplacement y)‖ₑ *
            ENNReal.ofReal (Real.exp (κ * Real.sqrt
              (infraredScale D.shell k * ‖z - rgIntegerDisplacement y‖)))) ≤
          ENNReal.ofReal C := by
  obtain ⟨C, c, hC, hc, hrow⟩ := jetCircularSampling_row_bound
  refine ⟨C, c, hC, hc, ?_⟩
  intro D k hm
  obtain ⟨hd, hchart⟩ := jetEnlargedSamplingRadius_chart D k hm
  have hs : 0 ≤ infraredScale D.shell k :=
    (div_pos D.shell.dStar.property (by positivity : 0 < (2 : ℝ) ^ k)).le
  have hsd : infraredScale D.shell k ≤ jetEnlargedSamplingRadius D k := by
    unfold jetEnlargedSamplingRadius
    have hh := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) ‖jetAdaptedMomentumInverse D‖)
      (show 0 ≤ 2 * infraredScale D.shell k by positivity)
    linarith
  exact hrow _ _ hs hsd hd (by linarith)

end TiltedIsing.Impl.RG
