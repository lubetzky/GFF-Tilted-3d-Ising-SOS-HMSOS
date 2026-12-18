-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstNodeEnvelope
public import TiltedIsing.Impl.RG.FirstTreesPatchProducts

/-! # Per-input envelopes of an ordered ultraviolet tuple -/

public section

namespace TiltedIsing.Impl.RG

/-- Regroup the occurrence costs and the internal spatial reserve by
input. The determinant denominator and the reserve appear once per
input in both the pinned and the unpinned bounds (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_occurrenceCosts_prod_eq
    {V : Type*} [Fintype V] [LinearOrder V] (n : V → ℕ)
    (external gram : FirstTreePatchLabel n → ℝ)
    (hext : ∀ x, 0 ≤ external x)
    (coef det : V → ℂ) (size : V → ℝ) (a : ℝ) :
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let cost (x : FirstTreePatchLabel n) := external x + max 1 (gram x)
    (∏ v, ‖coef v / det v‖) * ((∏ j, cost (label j)) * Real.exp (a * ∑ v, size v)) =
      ∏ v, ‖coef v / det v‖ *
        firstNodeCompletedEnvelope
          (fun j => external (⟨v, j⟩, true)) (fun j => max 1 (gram (⟨v, j⟩, true)))
          (fun j => external (⟨v, j⟩, false)) (fun j => max 1 (gram (⟨v, j⟩, false))) *
        Real.exp (a * size v) := by
  classical
  intro label cost
  have hmax (x : FirstTreePatchLabel n) : max 1 (cost x) = cost x :=
    max_eq_right ((le_max_left 1 (gram x)).trans (le_add_of_nonneg_left (hext x)))
  change (∏ v, ‖coef v / det v‖) *
      ((∏ j, cost (firstTreeInputSlotLabel (firstTreePatchWord n) j)) *
        Real.exp (a * ∑ v, size v)) = _
  rw [firstTreeSlotProduct_labels, Finset.mul_sum, Real.exp_sum, ← mul_assoc,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  simp only [firstTreePatchWord, List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn,
    Function.comp_apply, firstNodeCompletedEnvelope]
  change ‖coef v / det v‖ * ((∏ j, cost (⟨v, j⟩, true)) * ∏ j, cost (⟨v, j⟩, false)) *
      Real.exp (a * size v) =
    ‖coef v / det v‖ * ((∏ j, max 1 (cost (⟨v, j⟩, true))) *
      ∏ j, max 1 (cost (⟨v, j⟩, false))) * Real.exp (a * size v)
  simp only [hmax]

end TiltedIsing.Impl.RG
