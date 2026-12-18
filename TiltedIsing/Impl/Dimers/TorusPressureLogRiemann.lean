-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureMovingCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Logarithmic pressure Riemann sums on separated twisted grids

The cutoff threshold is m^(-3/4), and the counting strip has width
m^(-1/2). The quadrature and sampled-tail errors are O(m^(-1/4)).
The limit is the frozen free pressure, with its source normalization.
-/

public section

open Classical MeasureTheory Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Dimers

open RG

private theorem movingCutoff_error_eq (x c A B K : ℝ) (hx : 0 < x) (hc : 0 < c) :
    x ^ (-(3 / 4 : ℝ)) * (A + 2 * B *
        ((2 * x ^ (-(1 / 2 : ℝ)) / (2 * Real.pi / x) + 1) / c +
          1 / x ^ (-(1 / 2 : ℝ)))) + K / (x * x ^ (-(3 / 4 : ℝ))) =
      (A + 2 * B / c) * x ^ (-(3 / 4 : ℝ)) +
        (2 * B / (Real.pi * c) + 2 * B + K) * x ^ (-(1 / 4 : ℝ)) := by
  have hprod : x ^ (-(3 / 4 : ℝ)) * x ^ (-(1 / 2 : ℝ)) * x = x ^ (-(1 / 4 : ℝ)) := by
    calc
      _ = x ^ (-(3 / 4 : ℝ) + -(1 / 2 : ℝ)) * x ^ (1 : ℝ) := by
        rw [Real.rpow_add hx, Real.rpow_one]
      _ = x ^ (-(3 / 4 : ℝ) + -(1 / 2 : ℝ) + 1) := (Real.rpow_add hx _ _).symm
      _ = _ := by norm_num
  have hdiv : x ^ (-(3 / 4 : ℝ)) / x ^ (-(1 / 2 : ℝ)) = x ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_sub hx]
    norm_num
  have hbase : x * x ^ (-(3 / 4 : ℝ)) = x ^ (1 / 4 : ℝ) := by
    calc
      _ = x ^ (1 : ℝ) * x ^ (-(3 / 4 : ℝ)) := by rw [Real.rpow_one]
      _ = x ^ ((1 : ℝ) + -(3 / 4 : ℝ)) := (Real.rpow_add hx _ _).symm
      _ = _ := by norm_num
  have hinv : (x * x ^ (-(3 / 4 : ℝ)))⁻¹ = x ^ (-(1 / 4 : ℝ)) := by
    rw [hbase, Real.rpow_neg hx.le]
  have hstrip : 2 * x ^ (-(1 / 2 : ℝ)) / (2 * Real.pi / x) =
      x ^ (-(1 / 2 : ℝ)) * x / Real.pi := by
    field_simp
  rw [hstrip]
  calc
    _ = (A + 2 * B / c) * x ^ (-(3 / 4 : ℝ)) +
        (2 * B / (Real.pi * c)) * (x ^ (-(3 / 4 : ℝ)) * x ^ (-(1 / 2 : ℝ)) * x) +
        2 * B * (x ^ (-(3 / 4 : ℝ)) / x ^ (-(1 / 2 : ℝ))) +
        K * (x * x ^ (-(3 / 4 : ℝ)))⁻¹ := by ring
    _ = _ := by rw [hprod, hdiv, hinv]; ring

/-- The logarithmic Riemann sums converge along every sequence of uniform
twisted grids staying c/m away from both simple liquid zeros. The source
side length is m=n+3; offsets 0 and 1/2 cover the seam twists after reindexing.
All analytic inputs, including the reciprocal envelope and logarithmic tail
control, are proved internally. -/
theorem pressureTaggedLogSum_tendsto_of_separated (w : LiquidHoneycombWeights)
    (τ₁ τ₂ : ℕ → ℝ) (hτ₁ : ∀ n, τ₁ n ∈ Set.Icc (0 : ℝ) 1)
    (hτ₂ : ∀ n, τ₂ n ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) (hc : 0 < c)
    (hplus : ∀ n, ∀ i < n + 3, ∀ j < n + 3,
      c / ((n + 3 : ℕ) : ℝ) ≤
        momentumNorm (pressureTaggedGrid (n + 3) (τ₁ n) (τ₂ n) i j - liquidRootPlus w))
    (hminus : ∀ n, ∀ i < n + 3, ∀ j < n + 3,
      c / ((n + 3 : ℕ) : ℝ) ≤
        momentumNorm (pressureTaggedGrid (n + 3) (τ₁ n) (τ₂ n) i j - liquidRootMinus w)) :
    Tendsto (fun n => pressureTaggedLogSum w (n + 3) (τ₁ n) (τ₂ n))
      atTop (𝓝 (freeDimerPressure w)) := by
  obtain ⟨A, B, hA, hB, hrec⟩ := pressureTaggedGrid_reciprocalSymbolSum_le w
  let x := fun n : ℕ => ((n + 3 : ℕ) : ℝ)
  let δ := fun n : ℕ => x n ^ (-(3 / 4 : ℝ))
  have hx (n : ℕ) : 0 < x n := by dsimp [x]; positivity
  have hx1 (n : ℕ) : 1 ≤ x n := by dsimp [x]; norm_cast; omega
  have hδ (n : ℕ) : 0 < δ n ∧ δ n ≤ 1 :=
    ⟨Real.rpow_pos_of_pos (hx n) _, Real.rpow_le_one_of_one_le_of_nonpos (hx1 n) (by norm_num)⟩
  have hxlim : Tendsto x atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
  have hδlim : Tendsto δ atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (3 / 4 : ℝ))).comp hxlim
  have hquarter : Tendsto (fun n => x n ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp hxlim
  have hint := pressureCutoffIntegral_tendsto_of_threshold w δ hδ hδlim
  let K := 4 * Real.pi * (w.b + w.c)
  let E := fun n : ℕ => (A + 2 * B / c) * δ n +
    (2 * B / (Real.pi * c) + 2 * B + K) * x n ^ (-(1 / 4 : ℝ))
  have hElim : Tendsto E atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (hδlim.const_mul (A + 2 * B / c)).add
        (hquarter.const_mul (2 * B / (Real.pi * c) + 2 * B + K))
  have herror (n : ℕ) :
      |pressureTaggedLogSum w (n + 3) (τ₁ n) (τ₂ n) - pressureCutoffIntegral w (δ n)| ≤ E n := by
    let r := x n ^ (-(1 / 2 : ℝ))
    have hr : 0 < r := Real.rpow_pos_of_pos (hx n) _
    obtain ⟨hnz, hR⟩ := hrec (n + 3) (by omega) (τ₁ n) (τ₂ n) (hτ₁ n) (hτ₂ n)
      c r hc hr (hplus n) (hminus n)
    have htail := pressureTaggedLogSum_cutoff_error_of_reciprocal_bound w (n + 3)
      (τ₁ n) (τ₂ n) (δ n) _ (hδ n).1 hnz hR
    have hquad := pressureCutoffLog_quadrature_error w (n + 3) (by omega)
      (δ n) (hδ n).1 (τ₁ n) (τ₂ n) (hτ₁ n) (hτ₂ n)
    change |pressureTaggedCutoffSum w (n + 3) (τ₁ n) (τ₂ n) (δ n) -
      pressureCutoffIntegral w (δ n)| ≤ K / (x n * δ n) at hquad
    calc
      _ ≤ |pressureTaggedLogSum w (n + 3) (τ₁ n) (τ₂ n) -
          pressureTaggedCutoffSum w (n + 3) (τ₁ n) (τ₂ n) (δ n)| +
        |pressureTaggedCutoffSum w (n + 3) (τ₁ n) (τ₂ n) (δ n) -
          pressureCutoffIntegral w (δ n)| := abs_sub_le _ _ _
      _ ≤ δ n * (A + 2 * B * ((2 * r / (2 * Real.pi / x n) + 1) / c + 1 / r)) +
          K / (x n * δ n) := add_le_add htail hquad
      _ = E n := movingCutoff_error_eq (x n) c A B K (hx n) hc
  have hdiff : Tendsto (fun n => pressureTaggedLogSum w (n + 3) (τ₁ n) (τ₂ n) -
      pressureCutoffIntegral w (δ n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hElim
    intro n
    simpa only [Real.norm_eq_abs] using herror n
  simpa only [sub_add_cancel, zero_add] using hdiff.add hint

end TiltedIsing.Impl.Dimers
