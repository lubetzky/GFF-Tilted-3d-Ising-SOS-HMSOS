-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberArrowBudget

/-! # Uniform first-fiber footprint budget

Eq. (3.24) [`eq:interface-first-budget`]; the proof of Proposition 3.25 [`prop:interface-positive-budget`]. All thresholds and constants
precede the quotient and the reference. The only analytic threshold
comes from the unconditional actual quotient activity theorem.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris

/-- `prop:interface-positive-budget#uniform-first-fiber` (the proof of Proposition 3.25 [`prop:interface-positive-budget`]).
The constants are independent of every intermediate SOS reference. -/
theorem interfacePositiveBudget_uniformFirstFiber :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
        (W : Finset (QuotientReferenceFace Q S)),
      interfaceFirstBudgetSum t Q S W ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card)) := by
  obtain ⟨tA,hA⟩ := quotientOneStep_estimates_node.2.2.2.1
  apply interfacePositiveBudget_uniformFirstFiber_of_activityBound tA
  intro t ht Q S W D hD
  apply (hA t Q S D ht).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  have hcount : (quotientReferenceArrowCount Q S D : ℝ) ≤
      interfaceFirstBudgetFootprintCount Q S W D := by
    exact_mod_cast quotientReferenceArrowCount_le_physicalFootprint Q S W D hD
  have hm := mul_le_mul_of_nonneg_left hcount
    (show 0 ≤ 2 * Real.exp (-t / 64) by positivity)
  linarith

/-- `eq:interface-first-budget` (eq. (3.24) [`eq:interface-first-budget`]). Fixing any SOS reference
retains the same rate and threshold supplied by the uniform theorem. -/
theorem interfaceFirstBudget :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : FiniteTransverseQuotient)
      (S : QuotientPeriodicHeight Q), ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
      ∀ W : Finset (QuotientReferenceFace Q S),
      interfaceFirstBudgetSum t Q S W ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card)) := by
  obtain ⟨C,t₀,hC,h⟩ := interfacePositiveBudget_uniformFirstFiber
  exact ⟨C,hC,fun Q S => ⟨t₀,fun t ht W => h t ht Q S W⟩⟩

end TiltedIsing.Impl.Interface

/-!
## `prop:interface-positive-budget#uniform-first-fiber`

```lean
theorem interfacePositiveBudget_uniformFirstFiber :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (Q : FiniteTransverseQuotient) (S : QuotientPeriodicHeight Q)
        (W : Finset (QuotientReferenceFace Q S)),
      interfaceFirstBudgetSum t Q S W ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card))
```
* No source hypotheses: no activity or geometric bound is assumed.
* Common constant and threshold before all references: `∃ C t₀`.
* Every sufficiently large inverse temperature: `∀ t, t₀ ≤ t →`.
* Every varying SOS reference and physical quotient: `∀ Q S`.
* Every finite patch of its actual oriented reference plaquette orbits: `∀ W`.
* Compatible families with full footprints in W, actual excess-weighted
  activities: the previously proved `interfaceFirstBudgetSum`.
* Conclusion and rate: the displayed inequality with `C * exp (-t/64)`.

## `eq:interface-first-budget`

```lean
theorem interfaceFirstBudget :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : FiniteTransverseQuotient)
      (S : QuotientPeriodicHeight Q), ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
      ∀ W : Finset (QuotientReferenceFace Q S),
      interfaceFirstBudgetSum t Q S W ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * W.card))
```
* Fixed SOS reference: `∀ Q S`, preceding its threshold.
* Sufficiently large t and every finite reference patch: `∃ t₀, ∀ t, t₀ ≤ t → ∀ W`.
* No added premise; compatible actual activities and footprint restrictions
  are exactly those of `interfaceFirstBudgetSum`.
* Source conclusion: the displayed exponential footprint budget.

## Constants

The activity threshold `tA` is chosen before every quotient and height
by the fourth conjunct of `quotientOneStep_estimates_node`. Its arrow
count is bounded by the complete physical footprint count by an actual
injection of directional wall levels into oriented physical face orbits.
The existing reduction uses 25 incidences per physical face, the support
count `|W| 64^m`, numerical support rate 256, and threshold 128. It
chooses `C = 2*25+256 = 306` and `t₀ = max tA 128`. None of these
choices depends on S, periods, offsets, patch size or supports. The
support count uses the induced support graph with paths inside D.
-/
