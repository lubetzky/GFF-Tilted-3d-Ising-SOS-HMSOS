-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Tactic

/-! # Unit labels and deletions in Gram representations

Lemma 5.9 [`lem:correct-gram`]; the proof of Lemma 5.9 [`lem:correct-gram`]. Restricting the index families merely
selects their original vectors. The tensor identity below proves that
unit labels attached to different monomials preserve each vector norm.
-/

public section
open scoped TensorProduct InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Tensoring each occurrence vector with its monomial's unit label
gives the stated decorated covariance and preserves its norm bound. -/
theorem correctGram_unitLabels
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {X Y : Type*} (A : X → H) (B : Y → H) (a : X → E) (b : Y → E)
    (ha : ∀ x, ‖a x‖ = 1) (hb : ∀ y, ‖b y‖ = 1) :
    (∀ x y, ⟪a x ⊗ₜ[ℂ] A x, b y ⊗ₜ[ℂ] B y⟫_ℂ =
      ⟪a x, b y⟫_ℂ * ⟪A x, B y⟫_ℂ) ∧
    (∀ x, ‖a x ⊗ₜ[ℂ] A x‖ = ‖A x‖) ∧
    (∀ y, ‖b y ⊗ₜ[ℂ] B y‖ = ‖B y‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact TensorProduct.inner_tmul ℂ _ _ _ _
  · intro x
    rw [TensorProduct.norm_tmul, ha, one_mul]
  · intro y
    rw [TensorProduct.norm_tmul, hb, one_mul]

/-- Arbitrary row or column deletion preserves every previously proved
Gram identity and vector bound. No square-size or injectivity premise is needed. -/
theorem correctGram_reindex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X Y X' Y' : Type*} (A : X → H) (B : Y → H) (K : X → Y → ℂ)
    (hK : ∀ x y, K x y = ⟪A x, B y⟫_ℂ)
    (a b : ℝ) (hA : ∀ x, ‖A x‖ ≤ a) (hB : ∀ y, ‖B y‖ ≤ b)
    (r : X' → X) (c : Y' → Y) :
    (∀ x y, K (r x) (c y) = ⟪A (r x), B (c y)⟫_ℂ) ∧
      (∀ x, ‖A (r x)‖ ≤ a) ∧ (∀ y, ‖B (c y)‖ ≤ b) :=
  ⟨fun x y => hK _ _, fun x => hA _, fun y => hB _⟩

end TiltedIsing.Impl.RG
