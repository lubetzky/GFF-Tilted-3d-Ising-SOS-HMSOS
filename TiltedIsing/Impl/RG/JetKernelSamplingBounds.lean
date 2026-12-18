-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSamplingMeasure
public import TiltedIsing.Impl.RG.RenormalizedTreeRealShiftShell
import Mathlib.Tactic

/-!
# Uniform sampling bounds at real offsets

The constant `c_S`. The Fourier kernel is used
only in interpolation remainders, and real offsets are included in the
supremum before the scale is chosen.
-/

public section
open Classical
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Continuous Gevrey decay of the sampling kernel, uniformly in scale. -/
theorem jetSampling_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (h : ℕ) (x : ℝ × ℝ),
      ‖shellInverseFourierInterpolation (renormalizedExternalCutoff D h) x‖ ≤
        C * (2 * infraredScale D h) ^ 2 *
          Real.exp (-c * Real.sqrt (2 * infraredScale D h * momentumNorm x)) := by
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
  intro D h x
  have hs : 0 < 2 * infraredScale D h := by
    have hp := div_pos D.dStar.property (show (0 : ℝ) < 2 ^ h by positivity)
    exact mul_pos (by norm_num) hp
  have he : firstIntegrationRescaledSymbol f (2 * infraredScale D h) 0 0 =
      renormalizedExternalCutoff D h := by
    funext q
    simp only [firstIntegrationRescaledSymbol, pow_zero, one_mul, sub_zero,
      renormalizedExternalCutoff, f]
  have hh := hb () (2 * infraredScale D h) hs 0 0 x
  rw [he] at hh
  simpa only [zero_add] using hh

/-- The weighted L1 cost of a sampling kernel is uniform over ALL real
translations, including translations depending on Taylor parameters. -/
theorem jetSampling_realOffset_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (h : ℕ),
      2 * infraredScale D h ≤ 1 → ∀ κ : ℝ, κ ≤ c → ∀ v : ℝ × ℝ,
      Summable (fun x : ℤ × ℤ =>
        ‖shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
          (((x.1 : ℝ), (x.2 : ℝ)) + v)‖ *
          Real.exp (κ * Real.sqrt (2 * infraredScale D h *
            momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)))) ∧
      (∑' x : ℤ × ℤ,
        ‖shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
          (((x.1 : ℝ), (x.2 : ℝ)) + v)‖ *
          Real.exp (κ * Real.sqrt (2 * infraredScale D h *
            momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)))) ≤ C := by
  obtain ⟨A, a, hA, ha, hb⟩ := jetSampling_decay
  obtain ⟨B, hB, hsum⟩ := renormalizedRealShift_decay_sum (a / 2) 1 (by positivity) (by norm_num)
  refine ⟨A * B, a / 2, mul_pos hA hB, by positivity, ?_⟩
  intro D h hd κ hκ v
  let d := 2 * infraredScale D h
  have hd0 : 0 < d := by
    have := D.dStar.property
    dsimp [d, infraredScale]
    positivity
  let row := fun x : ℤ × ℤ =>
    ‖shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
      (((x.1 : ℝ), (x.2 : ℝ)) + v)‖ *
      Real.exp (κ * Real.sqrt (d * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)))
  have hpoint (x : ℤ × ℤ) : row x ≤ (A * d ^ 2) *
      Real.exp (-(a / 2) * Real.sqrt (d * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v))) := by
    let r := Real.sqrt (d * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v))
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    calc
      row x ≤ (A * d ^ 2 * Real.exp (-a * r)) * Real.exp (κ * r) :=
        mul_le_mul_of_nonneg_right (hb D h _) (Real.exp_pos _).le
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

end TiltedIsing.Impl.RG
