-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.Defs.MatchingRecord
public import TiltedIsing.External.Defs.MatchingRecordEntropy
public import TiltedIsing.External.Defs.EntropyRectangle
public import TiltedIsing.External.Defs.MatchingRectangleEntropy
public import TiltedIsing.Impl.Dimers.EntropyPatch
public import TiltedIsing.Impl.Dimers.EntropyRandom
public import TiltedIsing.Impl.Dimers.EntropyLimit
import Mathlib.Tactic

/-!
# Matching-edge records of finite blocks

All entropies in this module are those of actual restrictions of a complete matching,
under the given probability measure (the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory
open TiltedIsing.Impl.Lozenge

theorem measurable_matchingRecord (S : Finset HexVertex) : Measurable (matchingRecord S) := by
  exact measurable_pi_iff.mpr fun v => (measurable_pi_apply v.1).comp measurable_subtype_coe

theorem matchingRecordEntropy_nonneg (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (S : Finset HexVertex) : 0 ≤ matchingRecordEntropy μ S :=
  shannonEntropy_nonneg (finiteRecordLaw_isProbability μ _ (measurable_matchingRecord S))

theorem matchingRecordEntropy_le (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (S : Finset HexVertex) :
    matchingRecordEntropy μ S ≤ S.card * Real.log 3 := by
  have h := shannonEntropy_le_log_card
    (finiteRecordLaw_isProbability μ _ (measurable_matchingRecord S))
  simpa [Fintype.card_fun, Real.log_pow, matchingRecordEntropy, recordEntropy] using h

/-- Subadditivity for two finite sets; overlap causes no difficulty. -/
theorem matchingRecordEntropy_union_le (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (S V : Finset HexVertex) :
    matchingRecordEntropy μ (S ∪ V) ≤ matchingRecordEntropy μ S + matchingRecordEntropy μ V := by
  classical
  let f : ((S → Fin 3) × (V → Fin 3)) → (↥(S ∪ V) → Fin 3) := fun z v =>
    if hv : v.1 ∈ S then z.1 ⟨v.1,hv⟩
    else z.2 ⟨v.1, (Finset.mem_union.mp v.2).resolve_left hv⟩
  have he : matchingRecord (S ∪ V) = f ∘
      (fun T : PlaneHoneycombMatching => (matchingRecord S T, matchingRecord V T)) := by
    funext T v
    dsimp [f, matchingRecord]
    split_ifs <;> rfl
  unfold matchingRecordEntropy
  rw [he]
  exact (recordEntropy_comp_le μ _
    ((measurable_matchingRecord S).prodMk (measurable_matchingRecord V)) f).trans
      (recordEntropy_pair_le μ _ _ (measurable_matchingRecord S) (measurable_matchingRecord V))

/-- Translation as a bijection of plane honeycomb vertices. -/
@[expose] def entropyTranslateEquiv (t : HexCoord) : HexVertex ≃ HexVertex where
  toFun := translateHex t
  invFun := translateHex (-t)
  left_inv v := by simp [translateHex]
  right_inv v := by simp [translateHex]

/-- Translating the matching inside a cylinder preserves its finite law under the
cylinder-wise definition of translation invariance. -/
theorem matchingRecordLaw_translation (μ : Measure PlaneHoneycombMatching)
    (hμ : IsTranslationInvariant μ) (S : Finset HexVertex) (t : HexCoord) :
    finiteRecordLaw μ (matchingRecord S ∘ translatePlaneMatching t) =
      finiteRecordLaw μ (matchingRecord S) := by
  funext η
  apply congrArg ENNReal.toReal
  have h := hμ t S η
  convert h using 1 <;> congr 1 <;> ext T <;>
    simp [matchingRecord, Function.comp_def, funext_iff]

/-- Entropy is invariant under translation of the finite vertex set. -/
theorem matchingRecordEntropy_translation (μ : Measure PlaneHoneycombMatching)
    (hμ : IsTranslationInvariant μ) (S : Finset HexVertex) (t : HexCoord) :
    matchingRecordEntropy μ (S.map (entropyTranslateEquiv t).toEmbedding) =
      matchingRecordEntropy μ S := by
  let e := Finset.equivMap (entropyTranslateEquiv t).toEmbedding S
  let eF : ((S.map (entropyTranslateEquiv t).toEmbedding) → Fin 3) ≃ (S → Fin 3) :=
    { toFun := fun z v => z (e v)
      invFun := fun z v => z (e.symm v)
      left_inv := fun z => by funext v; simp
      right_inv := fun z => by funext v; simp }
  have h := recordEntropy_equiv μ (matchingRecord
    (S.map (entropyTranslateEquiv t).toEmbedding)) eF
  have he : eF ∘ matchingRecord (S.map (entropyTranslateEquiv t).toEmbedding) =
      matchingRecord S ∘ translatePlaneMatching (-t) := by
    funext T v
    change T.val (translateHex t v.1) = T.val (translateHex (-(-t)) v.1)
    rw [neg_neg]

  rw [he] at h
  unfold matchingRecordEntropy
  rw [← h]
  unfold recordEntropy
  rw [matchingRecordLaw_translation μ hμ]

@[simp] theorem mem_entropyRectangle (a b : ℕ) (v : HexVertex) :
    v ∈ entropyRectangle a b ↔
      0 ≤ v.1.1 ∧ v.1.1 < a ∧ 0 ≤ v.1.2 ∧ v.1.2 < b ∧ v.2 = true := by
  classical
  rw [entropyRectangle, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hp
    obtain ⟨hp0,hpa⟩ := Finset.mem_Ico.mp hp
    obtain ⟨hq0,hqb⟩ := Finset.mem_Ico.mp hq
    exact ⟨hp0,hpa,hq0,hqb,rfl⟩
  · intro hv
    exact ⟨v.1, Finset.mem_product.mpr
      ⟨Finset.mem_Ico.mpr ⟨hv.1,hv.2.1⟩, Finset.mem_Ico.mpr ⟨hv.2.2.1,hv.2.2.2.1⟩⟩,
      Prod.ext rfl hv.2.2.2.2.symm⟩

end TiltedIsing.Impl.Dimers

end
