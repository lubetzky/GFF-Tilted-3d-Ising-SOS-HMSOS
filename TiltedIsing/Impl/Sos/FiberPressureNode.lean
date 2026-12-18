-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveExpansionBudgets

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open scoped Classical

/-- Uniform pressure of the complete two-step history fiber, with the source cell area
`N₀ = n(n + Θ₁ + Θ₂)` (Corollary 4.14 [`cor:sos-fiber-pressure`]). -/
theorem sosFiberPressure_pressureBound :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
        1 ≤ (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          ENNReal.ofReal (Real.exp (-t * h.excess))) ∧
        (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          ENNReal.ofReal (Real.exp (-t * h.excess))) ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) *
            (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ))) := by
  obtain ⟨C, t₀, ε, hC, hb⟩ := sosPositiveBudget_node
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ
  let W := periodicFiberPressureWindow n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  have hW : (W : Set (SosExpansionPlaquette φ hφ)) = Set.univ := by
    ext q
    cases q <;> simp [W, periodicFiberPressureWindow, quotientReferenceWindowAll]
  have hall (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
      sosRestrictedHistoryAllowed φ hφ (W : Set _) h := by
    rw [hW]
    exact (sosExpansionHistoryFootprint_subset_iff h Set.univ).mp (Set.subset_univ _)
  have hsum := (hb t ht).2.2.2 n Θ₁ Θ₂ φ hφ (W : Set _)
  simp only [if_pos (hall _), Set.ncard_coe_finset] at hsum
  have hcard := (periodicFiberPressureWindow_card n Θ₁ Θ₂
    (Classical.choose φ.2) (sosOuterSurfaceReference φ hφ)).1
  change W.card = periodicFiberPressureArea n Θ₁ Θ₂ at hcard
  rw [hcard] at hsum
  refine ⟨?_, hsum.trans ?_⟩
  · have hsingle := ENNReal.le_tsum (f := fun h : twoStepHistory n Θ₁ Θ₂ φ hφ =>
      ENNReal.ofReal (Real.exp (-t * h.excess))) (sosExpansionEmptyHistory φ hφ)
    simpa [sosExpansionEmptyHistory, twoStepHistory.excess] using hsingle
  · apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (hb t ht).2.2.1 (Nat.cast_nonneg _)

end TiltedIsing.Impl.Sos

end

/-!
## `cor:sos-fiber-pressure#pressure-bound` (Corollary 4.14 [`cor:sos-fiber-pressure`])

```lean
theorem sosFiberPressure_pressureBound:
 ∃ C t₀ : ℝ, 0 < C ∧ ∀ t: ℝ, t₀ ≤ t →
 ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (hφ : IsMonotoneSurface φ.1),
 1 ≤ (∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ,
 ENNReal.ofReal (Real.exp (-t * h.excess))) ∧
 (∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ,
 ENNReal.ofReal (Real.exp (-t * h.excess))) ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) *
 (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ)))
```

* Absolute constants: `∃ C t₀` precedes temperature, periods, and reference.
* Sufficiently large temperature: `∀ t, t₀ ≤ t →`.
* Every monotone periodic reference: `φ` and `hφ`, on the periodic carrier.
* Complete two-step fiber: the actual `twoStepHistory` sum, weighted by its frozen-energy
 excess `h.excess = E₁ + E₂`, includes all finite defect families and intermediate surfaces.
* Lower bound: `1 ≤ …`, supplied by `sosExpansionEmptyHistory`.
* Upper bound: the final inequality with `periodicFiberPressureArea = n(n + Θ₁ + Θ₂)`;
 `periodicFiberPressureWindow_card` identifies this with the full reference window.
* No grouping or locality premise is required: the proved restricted history budget is applied
 to the full reference window. This is the pressure clause, not the TV clause of the corollary.
-/
