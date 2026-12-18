-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveBudgetLayers

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open scoped Classical

/-- Real-energy version of the two-stage absorption identity. The frozen energy difference is
kept verbatim, so the actual history sum can be used without changing its energy convention. -/
theorem sosBudget_twoStageRealBound_of_layerBounds
    {α : Type*} (E : α → ℝ) (inner : α → ENNReal)
    (t ε ε' : ℝ) (N : ℕ)
    (hinner : ∀ a, inner a ≤ ENNReal.ofReal (Real.exp (ε * ((N : ℝ) + E a))))
    (houter : (∑' a, ENNReal.ofReal (Real.exp (-(t - ε) * E a))) ≤
      ENNReal.ofReal (Real.exp (ε' * (N : ℝ)))) :
    (∑' a, ENNReal.ofReal (Real.exp (-t * E a)) * inner a) ≤
      ENNReal.ofReal (Real.exp ((ε + ε') * (N : ℝ))) := by
  have hfactor (a : α) :
      ENNReal.ofReal (Real.exp (-t * E a)) *
          ENNReal.ofReal (Real.exp (ε * ((N : ℝ) + E a))) =
        ENNReal.ofReal (Real.exp (ε * (N : ℝ))) *
          ENNReal.ofReal (Real.exp (-(t - ε) * E a)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ ∑' a, ENNReal.ofReal (Real.exp (-t * E a)) *
        ENNReal.ofReal (Real.exp (ε * ((N : ℝ) + E a))) := by
      apply ENNReal.tsum_le_tsum
      intro a
      exact mul_le_mul_of_nonneg_left (hinner a) (by positivity)
    _ = ENNReal.ofReal (Real.exp (ε * (N : ℝ))) *
        ∑' a, ENNReal.ofReal (Real.exp (-(t - ε) * E a)) := by
      simp_rw [hfactor]
      rw [ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (Real.exp (ε * (N : ℝ))) *
        ENNReal.ofReal (Real.exp (ε' * (N : ℝ))) := mul_le_mul_of_nonneg_left houter (by positivity)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 1
      ring

/-- A priori bound for the actual two-step histories with carried footprints in any set `W`
of reference plaquettes (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]). The constants and the one-step
rate are chosen before every reference, window, and period datum. -/
theorem sosPositiveBudget_node :
    ∃ (C t₀ : ℝ) (ε : ℝ → ℝ), 0 < C ∧
      ∀ t : ℝ, t₀ ≤ t →
        0 ≤ ε t ∧ 0 ≤ ε (t - ε t) ∧
        ε t + ε (t - ε t) ≤ C * Real.exp (-t / 64) ∧
        ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
          (hφ : IsMonotoneSurface φ.1)
          (W : Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
            (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
              (sosOuterSurfaceReference φ hφ)))),
          (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
            if sosRestrictedHistoryAllowed φ hφ W h then
              ENNReal.ofReal (Real.exp (-t * h.excess)) else 0) ≤
            ENNReal.ofReal (Real.exp ((ε t + ε (t - ε t)) * (W.ncard : ℝ))) := by
  obtain ⟨C₀, t₁, hC₀, hb⟩ := sosBudget_actualLayerBounds
  let ε : ℝ → ℝ := fun t => C₀ * Real.exp (-t / 64)
  refine ⟨C₀ * (1 + Real.exp (1 / 64)), max (t₁ + 1) (64 * Real.log C₀),
    ε, by positivity, ?_⟩
  intro t ht
  have ht₁ : t₁ + 1 ≤ t := le_trans (le_max_left _ _) ht
  have htlog : 64 * Real.log C₀ ≤ t := le_trans (le_max_right _ _) ht
  have heps : ε t ≤ 1 := by
    change C₀ * Real.exp (-t / 64) ≤ 1
    calc
      _ ≤ C₀ * Real.exp (-Real.log C₀) := by
        apply mul_le_mul_of_nonneg_left _ hC₀.le
        apply Real.exp_le_exp.mpr
        linarith
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hC₀]; exact mul_inv_cancel₀ hC₀.ne'
  have hshift : t₁ ≤ t - ε t := by linarith
  have heps0 (s : ℝ) : 0 ≤ ε s := by dsimp [ε]; positivity
  have hrate : ε t + ε (t - ε t) ≤
      C₀ * (1 + Real.exp (1 / 64)) * Real.exp (-t / 64) := by
    have hx : Real.exp (-(t - ε t) / 64) ≤
        Real.exp (-t / 64) * Real.exp (1 / 64) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have hm := mul_le_mul_of_nonneg_left hx hC₀.le
    dsimp only [ε]
    nlinarith
  refine ⟨heps0 t, heps0 _, hrate, ?_⟩
  intro n Θ₁ Θ₂ φ hφ W
  classical
  let A := {O : SosOuterHistoryLayer φ hφ // sosOuterHistoryLayerAllowed φ hφ O W}
  let E : A → ℝ := fun O =>
    (TiltedIsing.isingEnergy n O.1.intermediate : ℝ) - TiltedIsing.isingEnergy n φ.1
  let inner : A → ENNReal := fun O => ∑' I : SosInnerHistoryLayer O.1,
    if sosInnerHistoryLayerAllowed φ hφ W O.1 I then
      ENNReal.ofReal (Real.exp (-t *
        ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
          TiltedIsing.isingEnergy n O.1.intermediate))) else 0
  have hinner : ∀ O : A, inner O ≤
      ENNReal.ofReal (Real.exp (ε t * ((W.ncard : ℝ) + E O))) := by
    intro O
    exact (hb t (by linarith) n Θ₁ Θ₂ φ hφ W).2 O.1 O.2
  have houter : (∑' O : A, ENNReal.ofReal (Real.exp (-(t - ε t) * E O))) ≤
      ENNReal.ofReal (Real.exp (ε (t - ε t) * (W.ncard : ℝ))) :=
    (hb (t - ε t) hshift n Θ₁ Θ₂ φ hφ W).1
  have hsum := sosBudget_twoStageRealBound_of_layerBounds E inner t
    (ε t) (ε (t - ε t)) W.ncard hinner houter
  rw [sosRestrictedHistorySum_eq_iterated_actualLayers]
  have hr : (∑' O : A, ENNReal.ofReal (Real.exp (-t * E O)) * inner O) =
      ∑' O : SosOuterHistoryLayer φ hφ,
        if sosOuterHistoryLayerAllowed φ hφ O W then
          ENNReal.ofReal (Real.exp (-t *
            ((TiltedIsing.isingEnergy n O.intermediate : ℝ) - TiltedIsing.isingEnergy n φ.1))) *
            (∑' I : SosInnerHistoryLayer O,
              if sosInnerHistoryLayerAllowed φ hφ W O I then
                ENNReal.ofReal (Real.exp (-t *
                  ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
                    TiltedIsing.isingEnergy n O.intermediate))) else 0)
        else 0 := by
    let f : SosOuterHistoryLayer φ hφ → ENNReal := fun O =>
      ENNReal.ofReal (Real.exp (-t *
        ((TiltedIsing.isingEnergy n O.intermediate : ℝ) - TiltedIsing.isingEnergy n φ.1))) *
        (∑' I : SosInnerHistoryLayer O,
          if sosInnerHistoryLayerAllowed φ hφ W O I then
            ENNReal.ofReal (Real.exp (-t *
              ((TiltedIsing.isingEnergy n I.finalSurface : ℝ) -
                TiltedIsing.isingEnergy n O.intermediate))) else 0)
    change (∑' O : A, f O.1) =
      ∑' O, if sosOuterHistoryLayerAllowed φ hφ O W then f O else 0
    exact tsum_subtype {O | sosOuterHistoryLayerAllowed φ hφ O W} f
  rw [← hr]
  exact hsum

end TiltedIsing.Impl.Sos

end

/-!
## `st:sos-positive-budget` (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`])

```lean
theorem sosPositiveBudget_node:
 ∃ (C t₀ : ℝ) (ε : ℝ → ℝ), 0 < C ∧
 ∀ t: ℝ, t₀ ≤ t →
 0 ≤ ε t ∧ 0 ≤ ε (t - ε t) ∧
 ε t + ε (t - ε t) ≤ C * Real.exp (-t / 64) ∧
 ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (hφ : IsMonotoneSurface φ.1)
 (W: Set (QuotientReferencePlaquette (periodicFiberPressureQuotient n Θ₁ Θ₂)
 (periodicFiberPressureHeight n Θ₁ Θ₂ (Classical.choose φ.2)
 (sosOuterSurfaceReference φ hφ)))),
 (∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ,
 if sosRestrictedHistoryAllowed φ hφ W h then
 ENNReal.ofReal (Real.exp (-t * h.excess)) else 0) ≤
 ENNReal.ofReal (Real.exp ((ε t + ε (t - ε t)) * (W.ncard: ℝ)))
```

* Source reference hypothesis: `φ : PeriodicTorusSurface n Θ₁ Θ₂` and
 `hφ : IsMonotoneSurface φ.1`; the actual torus-history carrier is the standing
 periodic carrier and the history formalization.
* Source absolute constants: `∃ (C t₀ : ℝ) (ε : ℝ → ℝ)` precedes every
 temperature, period, reference and window; `0 < C` fixes a positive absolute bound.
* Source temperature quantifier: `∀ t: ℝ, t₀ ≤ t →` is “for sufficiently large t”.
* Source one-step rates: `ε t` and `ε (t - ε t)`; their nonnegativity is explicit.
* Source combined-rate conclusion (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]):
 `ε t + ε (t - ε t) ≤ C * Real.exp (-t / 64)`.
* Source period quantifiers: `∀ (n Θ₁ Θ₂ : ℕ+)`; no lower size or window
 embedding premise is added to the one-step budget.
* Source every-set window quantifier: `W: Set (QuotientReferencePlaquette …)`.
 No finiteness premise is needed: this reference carrier is finite, and
 `sosOuterPhysicalWindow_ncard` preserves `W.ncard` under the physical-face map.
* Source restricted histories (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]): the index is the actual
 `twoStepHistory`; `sosRestrictedHistoryAllowed` tests each outer footprint
 and each carried inner footprint against `W` on the common physical carrier.
* Source energy and empty history: the summand is the actual nonnegative weight
 `ENNReal.ofReal (Real.exp (-t * h.excess))`; the full history type includes the
 empty families and no witness choices are summed.
* Source sum estimate (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]): the final inequality has exponent
 `(ε t + ε (t - ε t)) * (W.ncard: ℝ)`; its finite right-hand side also gives
 finiteness and absolute summability of this nonnegative history sum.
* Proof ingredients are proved, not hypotheses: the exact quotient-family
 reindexing is `sosRestrictedHistorySum_eq_iterated_quotientFamilies`; the
 two a priori bounds are `sosBudget_actualLayerBounds`, using the intermediate
 area identity `sosPositiveBudget_intermediateReplacementWindow_area_from_outerPlaquettes`.

-/
