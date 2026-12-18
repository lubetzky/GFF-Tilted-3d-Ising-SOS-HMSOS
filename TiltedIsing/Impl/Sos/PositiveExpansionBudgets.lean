-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveExpansionCoefficients

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The empty history over the reference, contributing one (Step 1 of the proof of Proposition 3.19 [`st:sos-positive-budget`]; Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
noncomputable def sosExpansionEmptyHistory (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) : twoStepHistory n Θ₁ Θ₂ φ hφ := by
  have hsep₀ : AxisDefectFamilySeparated
      (∅ : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1)) := by
    simp [AxisDefectFamilySeparated]
  have hsep₁ : AxisDefectFamilySeparated
      (∅ : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 φ.1)) := by
    simp [AxisDefectFamilySeparated]
  have hpatch₀ : φ.1 = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 ∅ hsep₀ := by
    funext c
    simp [combineAxisDefectFamily]
  have hpatch₁ : φ.1 = combineAxisDefectFamily n Θ₁ Θ₂ 1 φ.1 ∅ hsep₁ := by
    funext c
    simp [combineAxisDefectFamily]
  have hmono := (twoStepHistory_perDefectAdmissibility_iff φ hφ ∅ hsep₀ φ.1 φ.2
    hpatch₀ ∅ hsep₁ φ.1 hpatch₁).mpr (by simp)
  exact ⟨∅, by simp, hsep₀, φ.1, φ.2, hmono.1, hpatch₀,
    tetris_eq_self_of_antitone 0 φ.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) 0) hφ.1,
    ∅, by simp, hsep₁, φ.1, φ.2, hmono.2, hpatch₁,
    tetris_eq_self_of_antitone 1 φ.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 (Classical.choose_spec φ.2) 1) hφ.2.1⟩

/-- The empty history is allowed in every window. -/
theorem sosExpansionEmptyHistory_allowed (P : Set (SosExpansionPlaquette φ hφ)) :
    sosRestrictedHistoryAllowed φ hφ P (sosExpansionEmptyHistory φ hφ) := by
  constructor <;> intro d <;> exact False.elim (Finset.notMem_empty _ d.2)

/-- Removing the empty-history term leaves room for every single-component coefficient. -/
theorem sosExpansionCoefficient_add_one_le_restricted (t : ℝ)
    (P : Set (SosExpansionPlaquette φ hφ)) :
    sosExpansionCoefficient t P + 1 ≤
      ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        if sosRestrictedHistoryAllowed φ hφ P h then
          ENNReal.ofReal (Real.exp (-t * h.excess)) else 0 := by
  let e := sosExpansionEmptyHistory φ hφ
  let f : twoStepHistory n Θ₁ Θ₂ φ hφ → ENNReal := fun h =>
    if sosRestrictedHistoryAllowed φ hφ P h then
      ENNReal.ofReal (Real.exp (-t * h.excess)) else 0
  have he : f e = 1 := by
    dsimp only [f, e]
    rw [if_pos (sosExpansionEmptyHistory_allowed P)]
    simp [e, sosExpansionEmptyHistory, twoStepHistory.excess]
  have hne (h : SosExpansionComponentHistory P) : h.1 ≠ e := by
    intro heq
    have hn := h.2.1.nonempty
    rw [heq] at hn
    obtain ⟨d⟩ := hn
    cases d with
    | inl a => exact Finset.notMem_empty _ a.2
    | inr g => exact Finset.notMem_empty _ g.2
  have htail : sosExpansionCoefficient t P ≤ ∑' h, if h = e then 0 else f h := by
    unfold sosExpansionCoefficient
    apply ENNReal.summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ => zero_le) (fun h => ?_) ENNReal.summable
    rw [if_neg (hne h)]
    change _ ≤ if sosRestrictedHistoryAllowed φ hφ P h.1 then _ else _
    rw [if_pos ((sosExpansionHistoryFootprint_subset_iff h.1 P).mp
      (by rw [h.2.2]))]
  change _ ≤ ∑' h, f h
  rw [ENNReal.tsum_eq_add_tsum_ite e, he, add_comm]
  exact add_le_add_right htail 1

/-- The single-coefficient budget follows from the history budget before grouping, with
absolute constants (eq. (3.21) [`eq:sos-single-coefficient-budget`]; Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). -/
theorem sosExpansion_singleCoefficientBudget :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1) (P : Set (SosExpansionPlaquette φ hφ)),
        sosExpansionCoefficient t P ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (P.ncard : ℝ)) - 1) := by
  obtain ⟨C, t₀, ε, hC, hb⟩ := sosPositiveBudget_node
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ P
  have hbound := (sosExpansionCoefficient_add_one_le_restricted t P).trans
    ((hb t ht).2.2.2 n Θ₁ Θ₂ φ hφ P)
  have hmajor : ENNReal.ofReal (Real.exp ((ε t + ε (t - ε t)) * (P.ncard : ℝ))) ≤
      ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (P.ncard : ℝ))) := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (hb t ht).2.2.1 (Nat.cast_nonneg _)
  have hh := (ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top (hbound.trans hmajor))
  rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one]
  exact hh

end TiltedIsing.Impl.Sos

end

/-!
## Statements

### Eq. (3.21) [`eq:sos-single-coefficient-budget`]

```lean
theorem sosExpansion_singleCoefficientBudget :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1) (P : Set (SosExpansionPlaquette φ hφ)),
        sosExpansionCoefficient t P ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (P.ncard : ℝ)) - 1)
```

* Absolute constants and a uniform sufficiently-large-temperature regime: `∃ C t₀`, then `∀ t`, `t₀ ≤ t`.
* For every monotone periodic reference: `∀ n Θ₁ Θ₂ φ hφ`.
* For every connected reference pattern, and in fact every reference subset: `∀ P`.
* The coefficient is the actual single-component history sum defined in PositiveExpansionCoefficients.
* The rate is the absolute function `C * exp (-t / 64)`; the conclusion is exactly `c ≤ exp (rate * |P|) − 1`.
* The subtraction reserves the genuine empty history; no grouping or locality premise is used.

-/
