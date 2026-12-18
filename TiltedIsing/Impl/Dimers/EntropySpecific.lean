-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.MatchingSpecificEntropy
public import TiltedIsing.Impl.Dimers.EntropyBlocks
import Mathlib.Tactic

/-!
# Specific entropy of stationary plane honeycomb matchings

The square-block limit is proved from rectangle subadditivity; no convergence rate is
assumed. This is `lem:entropy-patch#block-entropy-lower-bound`, the proof of Lemma 5.3 [`lem:entropy-patch`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped Topology
open TiltedIsing.Impl.Lozenge

theorem entropyRectangle_add_left (a c b : ℕ) :
    entropyRectangle (a+c) b = entropyRectangle a b ∪
      (entropyRectangle c b).map (entropyTranslateEquiv ((a : ℤ),0)).toEmbedding := by
  classical
  ext v
  simp only [Finset.mem_union, Finset.mem_map_equiv, mem_entropyRectangle]
  simp only [entropyTranslateEquiv, Equiv.coe_fn_symm_mk, translateHex,
    Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero, add_zero, Nat.cast_add,
    Equiv.coe_fn_mk, Equiv.symm_mk]
  cases hv : v.2 <;> simp [hv] <;> omega

theorem entropyRectangle_add_right (a b c : ℕ) :
    entropyRectangle a (b+c) = entropyRectangle a b ∪
      (entropyRectangle a c).map (entropyTranslateEquiv (0,(b : ℤ))).toEmbedding := by
  classical
  ext v
  simp only [Finset.mem_union, Finset.mem_map_equiv, mem_entropyRectangle]
  simp only [entropyTranslateEquiv, Equiv.coe_fn_symm_mk, translateHex,
    Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, neg_zero, add_zero, Nat.cast_add,
    Equiv.coe_fn_mk, Equiv.symm_mk]
  cases hv : v.2 <;> simp [hv] <;> omega

theorem matchingRectangleEntropy_subadditive_left (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (hμ : IsTranslationInvariant μ) (b : ℕ) :
    Subadditive (fun a => matchingRectangleEntropy μ a b) := by
  intro a c
  change matchingRecordEntropy μ (entropyRectangle (a+c) b) ≤
    matchingRecordEntropy μ (entropyRectangle a b) + matchingRecordEntropy μ (entropyRectangle c b)
  rw [entropyRectangle_add_left]
  exact (matchingRecordEntropy_union_le μ _ _).trans_eq
    (congrArg (matchingRecordEntropy μ (entropyRectangle a b) + ·)
      (matchingRecordEntropy_translation μ hμ _ _))

theorem matchingRectangleEntropy_subadditive_right (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (hμ : IsTranslationInvariant μ) (a : ℕ) :
    Subadditive (matchingRectangleEntropy μ a) := by
  intro b c
  unfold matchingRectangleEntropy
  rw [entropyRectangle_add_right]
  exact (matchingRecordEntropy_union_le μ _ _).trans_eq
    (congrArg (matchingRecordEntropy μ (entropyRectangle a b) + ·)
      (matchingRecordEntropy_translation μ hμ _ _))

theorem entropyRectangle_card (a b : ℕ) : (entropyRectangle a b).card = a*b := by
  rw [entropyRectangle, Finset.card_image_of_injective]
  · simp
  · intro p q h
    exact congrArg Prod.fst h

theorem matchingRectangleEntropy_area_bound (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (a b : ℕ) :
    matchingRectangleEntropy μ a b ≤ Real.log 3 * a * b := by
  have h := matchingRecordEntropy_le μ (entropyRectangle a b)
  rw [entropyRectangle_card, Nat.cast_mul] at h
  exact h.trans_eq (by ring)

/-- Node `lem:entropy-patch#block-entropy-lower-bound`: existence of the specific entropy
as a square-block limit, and the lower bound for every block. This holds for every
translation-invariant probability measure on complete plane honeycomb matchings. -/
theorem entropyPatch_block_entropy_lower_bound (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (hμ : IsTranslationInvariant μ) :
    Tendsto (fun L : ℕ => matchingRectangleEntropy μ L L / (L : ℝ)^2)
      atTop (𝓝 (matchingSpecificEntropy μ)) ∧
    ∀ L : ℕ, matchingSpecificEntropy μ * (L : ℝ)^2 ≤ matchingRectangleEntropy μ L L := by
  have h := rectangleSubadditive_square_limit (matchingRectangleEntropy μ) (Real.log 3)
    (by positivity) (matchingRectangleEntropy_subadditive_left μ hμ)
    (matchingRectangleEntropy_subadditive_right μ hμ)
    (fun a b => matchingRecordEntropy_nonneg μ _) (matchingRectangleEntropy_area_bound μ)
  refine ⟨h.1, fun L => ?_⟩
  by_cases hL : L = 0
  · subst L
    simpa [matchingRectangleEntropy] using matchingRecordEntropy_nonneg μ (entropyRectangle 0 0)
  · exact h.2 L (Nat.pos_of_ne_zero hL)

end TiltedIsing.Impl.Dimers

end
