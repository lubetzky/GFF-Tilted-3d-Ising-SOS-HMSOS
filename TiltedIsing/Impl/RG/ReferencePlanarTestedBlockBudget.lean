-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTestedActivePlacements
public import TiltedIsing.Impl.RG.ReferencePlanarBlockHistoryLimit
import Mathlib.Tactic

/-! # Summing active-placement error budgets within one block family -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem polarizedSum_difference_le {A B : Type*} [Fintype A] [Fintype B]
    (weight : ℝ) (hw : 0 ≤ weight) (T P : A → B → ℂ) (budget : A → B → ℝ≥0∞)
    (h : ∀ a b, ‖T a b - P a b‖ₑ ≤ budget a b) :
    ‖(weight : ℂ) * (∑ a, ∑ b, T a b) - (weight : ℂ) * (∑ a, ∑ b, P a b)‖ₑ ≤
      ENNReal.ofReal weight * ∑ a, ∑ b, budget a b := by
  have hc : ‖(weight : ℂ)‖ₑ = ENNReal.ofReal weight := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  rw [← mul_sub, enorm_mul, hc, ← Finset.sum_sub_distrib]
  refine mul_le_mul' le_rfl ((enorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_))
  rw [← Finset.sum_sub_distrib]
  exact (enorm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => h a b)

open scoped Classical in
/-- The actual normalized torus block test and its planar history sum
differ by at most the sum of the active placement errors, with their
original factorial multiplier. -/
theorem referencePlanar_p115_torusBlockPair_sub_historyPair_le_of_activeBounds
    {r q B d : ℕ} (w : ℝ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (N : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S) (hS : S.Nonempty)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin q)
    (L₀ : ℝ) [Fact (0 < L₀)]
    (Ftest : ((Fin u.card ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable Ftest)
    (K : ℝ) (hFb : ∀ x, ‖Ftest x‖ ≤ K) :
    let b := Fintype.card S
    let ι : Fin b ≃ S := (Fintype.equivFin S).symm
    let R (i : Fin b) := layout.couplingOrder (ι i)
    let Q (i : Fin b) := layout.sourceOrder (ι i)
    let F (i : Fin b) := (ι i).val.2.val
    let T : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
      layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
    let χ' (i : Fin b) := χ ∘ layout.sourceLabels (ι i)
    let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    let weight := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
      ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
    let block (l : ℤ) (a : ℕ) :=
      referenceUV_torusShellBlockContraction L hL M l a N v S layout χ u α
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let outer := referenceUV_wrappedCoefficientReanchor L₀ j
    let mul := ContinuousLinearMap.mul ℝ ℂ
    letI : ∀ i, Nonempty (Fin (R i + Q i)) := fun i => ⟨⟨0, layout.occupied (ι i)⟩⟩
    let root := ι.symm ⟨hS.choose, hS.choose_spec⟩
    ∀ budget : (∀ i, Fin (F i) → Bool × Bool) → (∀ i, Fin (F i) → Option (Fin u.card)) → ℝ≥0∞,
    (∀ (hocc : ∀ i, 0 < F i + Q i ∧ Even (F i))
      (β : ∀ i, Fin (F i) → Bool × Bool) (κ : ∀ i, Fin (F i) → Option (Fin u.card))
      (hκ : referenceUV_hasUniquePlacementLabels κ),
      let e := referenceUV_placedSlotEquiv κ hκ
      ∀ ha : (∀ a, α a = β (e a).1 (e a).2.val) ∧
        (¬ ∀ i j, (κ i j).isSome) ∧
        firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
          firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack,
      let j₀ (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
      let p := (referencePlanar_placedHistory_externalOrder β κ ha.2.2 e).choose
      ‖referencePlanar_p115_activePlacementPair L hL M h N v R F Q χ' j₀ T E u j β κ e L₀ Ftest -
        referencePlanar_p115_placementHistoryPair w h N R F Q j₀ χ' β κ T
          E u j ha.2.2 L₀ Ftest root p‖ₑ ≤ budget β κ) →
    ‖((L : ℂ)^2)⁻¹ * (∫ᵛ x, Ftest x ∂[mul; outer (wrap (block (h-1) 1 - block h 0))]) -
      referencePlanar_p115_blockHistoryPair w h N S layout hS χ u α j L₀ Ftest‖ₑ ≤
      ENNReal.ofReal weight * ∑ β, ∑ κ, budget β κ := by
  classical
  intro b ι R Q F T χ' E weight block wrap outer mul root budget hbudget
  have ht := referencePlanar_p115_torusBlockPair_eq_activeSum L hL M h N v hv
    S layout hS χ u α j L₀ Ftest hF K hFb
  dsimp only at ht
  have hwgt : 0 ≤ weight := by unfold weight; positivity
  change ‖((L : ℂ)^2)⁻¹ * (∫ᵛ x, Ftest x ∂[mul; outer (wrap (block (h-1) 1 - block h 0))]) -
    referencePlanar_p115_blockHistoryPair w h N S layout hS χ u α j L₀ Ftest‖ₑ ≤ _
  rw [ht]
  unfold referencePlanar_p115_blockHistoryPair
  dsimp only
  by_cases hocc : ∀ i, 0 < (ι i).val.2.val + layout.sourceOrder (ι i) ∧ Even (ι i).val.2.val
  · rw [dite_eq_left hocc, dite_eq_left hocc]
    refine polarizedSum_difference_le weight hwgt _ _ budget (fun β κ => ?_)
    by_cases hκ : referenceUV_hasUniquePlacementLabels κ
    · simp only [dite_eq_left hκ]
      by_cases ha : (∀ a, α a = β (referenceUV_placedSlotEquiv κ hκ a).1
          (referenceUV_placedSlotEquiv κ hκ a).2.val) ∧
          (¬ ∀ i j, (κ i j).isSome) ∧
          firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
            firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack
      · have he := hbudget hocc β κ hκ ha
        dsimp only [b, ι, F] at ha
        simpa only [b, ι, F, ite_eq_left ha, dite_eq_left ha] using he
      · dsimp only [b, ι, F] at ha
        simp only [b, ι, F, ite_eq_right ha, dite_eq_right ha, sub_self, enorm_zero, zero_le]
    · simp only [dite_eq_right hκ, sub_self, enorm_zero, zero_le]
  · rw [dite_eq_right hocc, dite_eq_right hocc, sub_self, enorm_zero]
    exact bot_le

end TiltedIsing.Impl.RG
