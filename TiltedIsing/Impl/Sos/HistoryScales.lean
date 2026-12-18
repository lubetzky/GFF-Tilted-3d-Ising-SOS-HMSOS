-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryProposition

@[expose] public section

namespace TiltedIsing.Impl.Sos

open Filter TiltedIsing.Impl.Lozenge

/-- The scales displayed in eq. (3.7) [`eq:history-scales`]. -/
noncomputable def historyBudget (β : ℝ) : ℝ := (⌈Real.sqrt β⌉₊ : ℝ)

noncomputable def historyRadius (β : ℝ) : ℝ := (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℝ)

noncomputable def historyLength (β : ℝ) : ℝ := (⌈β ^ (1 / 10 : ℝ)⌉₊ : ℝ)

noncomputable def historyThinThreshold (β : ℝ) : ℝ := β ^ (-(1 / 10 : ℝ))

/-- The source scales and their parameter hypotheses for `prop:stack-witness`
(§3.1.3 [`sec:periodic-hmsos`]). Every positive scale constant is admissible once
`β` is sufficiently large. -/
theorem historyScales :
    ∀ C : ℝ, 0 < C → ∀ᶠ β : ℝ in atTop,
      0 < β ∧
      historyBudget β = (⌈Real.sqrt β⌉₊ : ℝ) ∧
      historyRadius β = (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℝ) ∧
      historyLength β = (⌈β ^ (1 / 10 : ℝ)⌉₊ : ℝ) ∧
      historyThinThreshold β = β ^ (-(1 / 10 : ℝ)) ∧
      2 ≤ historyRadius β ∧
      C * historyRadius β ^ 2 ≤ historyLength β ∧
      C * historyLength β ≤ historyBudget β := by
  intro C hC
  have hD := witnessScales_eventually hC (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_gt_atTop (0 : ℝ), hD] with β hβ hDβ
  have hR : historyRadius β = witnessRadius β := rfl
  have hL : historyLength β = witnessLength β := rfl
  have hB : historyBudget β = witnessBudget β := by
    unfold historyBudget witnessBudget witnessPowerScale
    rw [Real.sqrt_eq_rpow]
  refine ⟨hβ, rfl, hR, hL, rfl, ?_, ?_, ?_⟩
  · rw [hR]
    exact hDβ.1
  · rw [hR, hL]
    exact hDβ.2.2.1
  · rw [hL, hB]
    exact hDβ.2.2.2.1

/-- The earlier existential-constant form of `historyScales`, retained for callers that only need
one positive constant (§3.1.3 [`sec:periodic-hmsos`]). -/
theorem historyScales_exists :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      0 < β ∧
      historyBudget β = (⌈Real.sqrt β⌉₊ : ℝ) ∧
      historyRadius β = (⌈β ^ (1 / 100 : ℝ)⌉₊ : ℝ) ∧
      historyLength β = (⌈β ^ (1 / 10 : ℝ)⌉₊ : ℝ) ∧
      historyThinThreshold β = β ^ (-(1 / 10 : ℝ)) ∧
      2 ≤ historyRadius β ∧
      C * historyRadius β ^ 2 ≤ historyLength β ∧
      C * historyLength β ≤ historyBudget β := by
  exact ⟨1, by norm_num, historyScales 1 (by norm_num : (0 : ℝ) < 1)⟩

end TiltedIsing.Impl.Sos

end
