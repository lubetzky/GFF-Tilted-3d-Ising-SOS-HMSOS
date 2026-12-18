-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RunningCurvatureMultipliers
import Mathlib.Tactic

/-! # Uniformity in the prescribed normalization history -/

public section
namespace TiltedIsing.Impl.RG

/-- The source prescribed history: its normalization starts at one,
successive ratios are close to one, and the common multipliers have
the specified fixed nonvanishing and Gevrey bounds (Lemma 5.20 [`lem:running-curvature`]).
-/
structure RunningCurvatureHistory (δ A R ε : ℝ) (Z : ℕ → ℝ)
    (a : ℕ → Fin 2 → ℝ × ℝ → ℂ) : Prop where
  initial : Z 0 = 1
  ratios : ∀ k, |Z (k + 1) / Z k - 1| ≤ ε
  multipliers : ∀ k flavor, RunningCurvatureMultiplierBounds δ A R (a k flavor)

/-- Starting at a later chart shell changes only the initial radius. -/
theorem runningCurvatureScale_add (D : InfraredShellData) (base k : ℕ) :
    infraredScale D (base + k) = infraredScale D base / (2 : ℝ) ^ k := by
  simp only [infraredScale, pow_add]
  ring

/-- The small starting radius is selected before every prescribed
history. This discharges the rescaled shell hypotheses uniformly from
the actual source dispersion and normalization-ratio assumptions.
-/
theorem runningCurvatureHistories_uniform_bounds
    (D : InfraredShellData) (δ A R : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hR : 0 < R) :
    ∃ d P B K T τ : ℝ, 0 < d ∧ 0 < P ∧ 0 < B ∧ 0 < K ∧ 0 < T ∧ 0 < τ ∧
    ∀ ε : ℝ, ε ≤ 1 / 2 → ∀ base : ℕ, infraredScale D base ≤ τ →
    ∀ (Z : ℕ → ℝ) (a : ℕ → Fin 2 → ℝ × ℝ → ℂ),
      RunningCurvatureHistory δ A R ε Z a → ∀ k flavor,
      RunningCurvatureShellBounds d P B K T
        (runningCurvatureSourceShell D (base + k) flavor (a k flavor)
          (infraredScale D (base + k) / Z k)) ∧
      infraredScale D (base + k) / Z k ≤
        infraredScale D base * (2 : ℝ) ^ (-((1 - runningCurvatureEta ε) * (k : ℝ))) := by
  obtain ⟨d, P, B, K, T, hd, hP, hB, hK, hT, hb⟩ :=
    runningCurvatureSourceShell_uniform_bounds D δ A R hδ hA hR
  let τ := min 1 (d / (2 * B))
  have hτ : 0 < τ := lt_min zero_lt_one (by positivity)
  refine ⟨d, P, B, K, T, τ, hd, hP, hB, hK, hT, hτ, ?_⟩
  intro ε hε base hbase Z a hh k flavor
  have hs₀ : 0 < infraredScale D base := by simp [infraredScale, D.dStar.property]
  have hs : 0 < infraredScale D (base + k) := by simp [infraredScale, D.dStar.property]
  have hε' : ε < 1 := by linarith
  have hZp := (runningNormalization_lower_bound hε' hh.initial hh.ratios k).1
  have hr : infraredScale D (base + k) / Z k ≤ infraredScale D base := by
    rw [runningCurvatureScale_add]
    exact (runningCurvatureRatio_bound hε' hs₀.le hh.initial hh.ratios k).trans
      (runningCurvatureRatio_le_initial hε hs₀.le k)
  have hr₁ : infraredScale D (base + k) / Z k ≤ 1 :=
    hr.trans (hbase.trans (min_le_left _ _))
  have hrB : (infraredScale D (base + k) / Z k) * B ≤ d / 2 := by
    have ht : infraredScale D base ≤ d / (2 * B) := hbase.trans (min_le_right _ _)
    have hh' := (le_div_iff₀ (by positivity : 0 < 2 * B)).mp ht
    nlinarith [mul_le_mul_of_nonneg_right hr hB.le]
  refine ⟨hb (a k flavor) (hh.multipliers k flavor) (base + k) flavor _
    (div_nonneg hs.le hZp.le) hr₁ hrB, ?_⟩
  rw [runningCurvatureScale_add, ← runningCurvatureRatio_eq_rpow hε']
  exact runningCurvatureRatio_bound hε' hs₀.le hh.initial hh.ratios k

end TiltedIsing.Impl.RG
