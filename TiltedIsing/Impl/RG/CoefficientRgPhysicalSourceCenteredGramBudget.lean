-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryGram
import Mathlib.Tactic

/-! # Extracting a common residual Gram bound from the centered BBF history -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The common residual Gram bound for the original history and its centered
versions. Centering changes sites while preserving the jet orders
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
@[expose] def sourceShellHistoryGramBudget {q r : ℕ}
    (s cΓ : ℝ) (a d : Fin q → JetLeg × (ℤ × ℤ)) (h : ContractionHistory q r) : ℝ :=
  (cΓ * s) ^ (q - r) *
    s ^ ((∑ i, (a (contractionResidualBlack h i)).1.2.order) +
      ∑ i, (d (contractionResidualWhite h i)).1.2.order)

/-- A site update preserves the leg, including its jet order. -/
@[simp] theorem sourceShellHistoryMoveSite_fst {q : ℕ}
    (a : Fin q → JetLeg × (ℤ × ℤ)) (i : Option (Fin q)) (x : ℤ × ℤ) (k : Fin q) :
    (sourceShellHistoryMoveSite a i x k).1 = (a k).1 := by
  cases i with
  | none => rfl
  | some i =>
    by_cases hk : k = i <;> simp [sourceShellHistoryMoveSite, hk]

/-- Pull out one common Gram bound from the retained phase and from both
successive move budgets. The selected differences retain the original
covariance arrays, with the black update included in the white term
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistoryCenteredBudget_le_gramBudget
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {q r : ℕ} (a d : Fin q → JetLeg × (ℤ × ℤ)) (h : ContractionHistory q r)
    (bi wi : Option (Fin q)) (x : ℤ × ℤ) (phase : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    let a' := sourceShellHistoryMoveSite a bi x
    let d' := sourceShellHistoryMoveSite d wi x
    let C : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a k) (d l)
    let C₁ : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a' k) (d l)
    let C₂ : Matrix (Fin q) (Fin q) ℂ := fun k l => g.value (a' k) (d' l)
    sourceShellHistoryCenteredBudget G a d h bi wi x phase R ≤
      (‖phase - 1‖ * ‖contractionCovarianceProduct C h‖ +
        bi.elim 0 (fun i => sourceShellHistoryMoveBudget h C C₁
          (Finset.univ.filter fun e => jetKernelOneStepHistoryBlackEmbedding h e = i)
          1 (R * ‖jetShellSite x - jetShellSite (a i).2‖)) +
        wi.elim 0 (fun i => sourceShellHistoryMoveBudget h C₁ C₂
          (Finset.univ.filter fun e => jetKernelOneStepHistoryWhiteEmbedding h e = i)
          1 (R * ‖jetShellSite x - jetShellSite (d i).2‖))) *
        sourceShellHistoryGramBudget s cΓ a d h := by
  let := G.normedGroup
  intro a' d' C C₁ C₂
  let B := sourceShellHistoryGramBudget s cΓ a d h
  have hG₀ : firstTreeResidualGramWeight (G.left ∘ a) (G.right ∘ d) h ≤ B :=
    G.residualGramWeight_le a d h
  have hG₁ : firstTreeResidualGramWeight (G.left ∘ a') (G.right ∘ d) h ≤ B := by
    simpa only [a', sourceShellHistoryMoveSite_fst, sourceShellHistoryGramBudget, B] using
      G.residualGramWeight_le a' d h
  have hmove (M N : Matrix (Fin q) (Fin q) ℂ) (F : Finset (Fin r))
      {u v : ℝ} (hu : u ≤ B) (hv : 0 ≤ v) :
      sourceShellHistoryMoveBudget h M N F u v ≤
        sourceShellHistoryMoveBudget h M N F 1 v * B := by
    unfold sourceShellHistoryMoveBudget
    rw [mul_one, mul_one, add_mul, mul_assoc ‖contractionCovarianceProduct M h‖]
    exact add_le_add
      (mul_le_mul_of_nonneg_left hu (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hv) (norm_nonneg _))
  unfold sourceShellHistoryCenteredBudget
  dsimp only
  rw [add_mul, add_mul, mul_assoc]
  refine add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hG₀ (norm_nonneg _)) (norm_nonneg _)) ?_) ?_
  · cases bi with
    | none => simp
    | some i => exact hmove C C₁ _ hG₀ (mul_nonneg hR (norm_nonneg _))
  · cases wi with
    | none => simp
    | some i => exact hmove C₁ C₂ _ hG₁ (mul_nonneg hR (norm_nonneg _))

/-- A selected marked slot is used by exactly one tree line. Restricting a
selected-line sum to this slot therefore produces that line's individual
cost (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistoryMoveBudget_eq_of_selected
    {q r : ℕ} (h : ContractionHistory q r) (C C' : Matrix (Fin q) (Fin q) ℂ)
    (e : Fin r ↪ Fin q) (v : Fin r) (gram displacement : ℝ) :
    sourceShellHistoryMoveBudget h C C'
        (Finset.univ.filter fun f => e f = e v) gram displacement =
      sourceShellHistoryLineDifference h C C' v * gram +
        ‖contractionCovarianceProduct C h‖ * (displacement * gram) := by
  have hfilter : (Finset.univ.filter fun f => e f = e v) = {v} := by
    ext f
    simp [e.injective.eq_iff]
  rw [sourceShellHistoryMoveBudget, hfilter, Finset.sum_singleton]

/-- When the marked slot is outside the selected lines, its move budget
contains only the ordinary selected product and a residual displacement
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellHistoryMoveBudget_eq_of_unselected
    {q r : ℕ} (h : ContractionHistory q r) (C C' : Matrix (Fin q) (Fin q) ℂ)
    (e : Fin r ↪ Fin q) (i : Fin q) (hi : i ∉ Set.range e) (gram displacement : ℝ) :
    sourceShellHistoryMoveBudget h C C'
        (Finset.univ.filter fun f => e f = i) gram displacement =
      ‖contractionCovarianceProduct C h‖ * (displacement * gram) := by
  have hfilter : (Finset.univ.filter fun f => e f = i) = ∅ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun hf => hi ⟨f, hf⟩
  simp [sourceShellHistoryMoveBudget, hfilter]

end TiltedIsing.Impl.RG
