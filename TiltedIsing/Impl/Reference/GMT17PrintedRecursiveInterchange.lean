-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedRecursiveSeries
import Mathlib.Tactic

/-! # The preparation and contraction of a convergent word series -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem norm_read_le_sumWords (P : TreeWords) (f : WordShape → ℂ) :
    ‖P.read f‖ ≤ P.sumWords (fun M => ‖M.2.weight * f (wordShape M)‖) := by
  rw [TreeWords.read_eq_sum_get, TreeWords.sumWords_eq_sum_get]
  exact norm_sum_le _ _

private theorem norm_wordCoordinate_le (w u : WordShape) : ‖wordCoordinate w u‖ ≤ 1 := by
  classical
  by_cases h : u = w <;> simp [wordCoordinate, h]

theorem norm_read_coordinate_le (P : TreeWords) (w : WordShape) :
    ‖P.read (wordCoordinate w)‖ ≤ P.weightMass := by
  refine (norm_read_le_sumWords P _).trans ?_
  rw [TreeWords.sumWords_eq_sum_get]
  change _ ≤ P.sumWords (fun M => ‖M.2.weight‖)
  rw [TreeWords.sumWords_eq_sum_get]
  exact Finset.sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_wordCoordinate_le _ _)

private theorem summable_occurrence_norm {P : Type*} (F : P → TreeWords)
    (g : PlacedWordOccurrence F → ℂ)
    (h : Summable fun p => ∑ i : Fin (F p).length, ‖g ⟨p, i⟩‖) :
    Summable (fun i => ‖g i‖) := by
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
  exact ⟨fun _ => (hasSum_fintype _).summable, by simpa only [tsum_fintype] using h⟩

private theorem tsum_occurrence {P : Type*} (F : P → TreeWords)
    (g : PlacedWordOccurrence F → ℂ) (h : Summable fun i => ‖g i‖) :
    (∑' i, g i) = ∑' p, ∑ i : Fin (F p).length, g ⟨p, i⟩ := by
  exact (h.of_norm.tsum_sigma).trans (tsum_congr fun _ => tsum_fintype _)

private theorem norm_placedWordSeries_summable {P : Type*} (F : P → TreeWords)
    (h : Summable fun p => (F p).weightMass) :
    Summable fun i : PlacedWordOccurrence F => ‖(placedOccurrenceWord F i).2.weight‖ := by
  apply summable_occurrence_norm F
  convert h using 1
  funext p
  exact ((F p).sumWords_eq_sum_get fun M => ‖M.2.weight‖).symm

/-- An absolutely dominated reader can be applied to the whole assembled word series. -/
theorem hasSum_placedWordSeries_read_of_summable_norm {P : Type*} (F : P → TreeWords)
    (f : WordShape → ℂ)
    (h : Summable fun p => (F p).sumWords (fun M => ‖M.2.weight * f (wordShape M)‖)) :
    HasSum (fun u => placedWordSeries F u * f u) (∑' p, (F p).read f) := by
  let g (i : PlacedWordOccurrence F) :=
    (placedOccurrenceWord F i).2.weight * f (wordShape (placedOccurrenceWord F i))
  have hg : Summable fun i => ‖g i‖ := summable_occurrence_norm F g <| h.congr fun p =>
    (F p).sumWords_eq_sum_get _
  have he : (∑' i, g i) = ∑' p, (F p).read f :=
    (tsum_occurrence F g hg).trans (tsum_congr fun p => ((F p).read_eq_sum_get f).symm)
  rw [← he]
  exact hasSum_sumWordCoefficients_apply_of_summable_norm _ _ f hg

/-- Coordinate evaluation gives the coefficient of the ordered word in the placement series. -/
theorem placedWordSeries_eq_tsum_read {P : Type*} (F : P → TreeWords)
    (h : Summable fun p => (F p).weightMass) (w : WordShape) :
    placedWordSeries F w = ∑' p, (F p).read (wordCoordinate w) := by
  have hnorm : Summable fun p => (F p).sumWords
      (fun M => ‖M.2.weight * wordCoordinate w (wordShape M)‖) := by
    apply h.of_nonneg_of_le
    · intro p
      rw [TreeWords.sumWords_eq_sum_get]
      positivity
    · intro p
      change _ ≤ (F p).sumWords (fun M => ‖M.2.weight‖)
      simp only [TreeWords.sumWords_eq_sum_get, norm_mul]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_of_le_one_right (norm_nonneg _) (norm_wordCoordinate_le _ _)
  have hs := hasSum_placedWordSeries_read_of_summable_norm F (wordCoordinate w) hnorm
  classical
  rw [← hs.tsum_eq]
  have hsingle := hasSum_single w (f := fun u => placedWordSeries F u * wordCoordinate w u)
    (fun u hu => by simp [wordCoordinate, hu])
  exact (by simp [wordCoordinate] : placedWordSeries F w =
    placedWordSeries F w * wordCoordinate w w).trans hsingle.tsum_eq.symm

/-- Termwise preparation agrees with preparation of the summed child action. -/
theorem prepareWordSeries_placedWordSeries_of_summable_mass {P : Type*}
    (F : P → TreeWords) (z : ℝ)
    (hprep : Summable fun p => (TreeWords.weightMass ((F p).flatMap (prepareWord z)))) :
    prepareWordSeries z (placedWordSeries F) =
      placedWordSeries (fun p => (F p).flatMap (prepareWord z)) := by
  funext w
  let f := wordCoordinate w
  have hm (M : WeightedWord) :
      M.2.weight * prepareWordTest z f (wordShape M) = (prepareWord z M).read f := by
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, TreeWords.read,
      TreeWords.sumWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
      (prepareWords_read z [M] f).symm
  have hn : Summable fun p => (F p).sumWords
      (fun M => ‖M.2.weight * prepareWordTest z f (wordShape M)‖) := by
    refine hprep.of_nonneg_of_le (fun p => by rw [TreeWords.sumWords_eq_sum_get]; positivity) ?_
    intro p
    rw [TreeWords.weightMass_flatMap]
    change _ ≤ (F p).sumWords (fun M => (prepareWord z M).weightMass)
    simp only [TreeWords.sumWords_eq_sum_get, hm]
    exact Finset.sum_le_sum fun i _ => norm_read_coordinate_le _ _
  rw [prepareWordSeries, (hasSum_placedWordSeries_read_of_summable_norm F _ hn).tsum_eq,
    placedWordSeries_eq_tsum_read _ hprep]
  exact tsum_congr fun p => (prepareWords_read z (F p) f).symm

private def childOccurrenceEquiv {n : ℕ} {P : Fin n → Type}
    (F : ∀ i, P i → TreeWords) :
    (Σ p : (∀ i, P i), ∀ i, Fin (F i (p i)).length) ≃ (∀ i, PlacedWordOccurrence (F i)) where
  toFun k i := ⟨k.1 i, k.2 i⟩
  invFun k := ⟨fun i => (k i).1, fun i => (k i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- At fixed child anchors the signed parent coefficient is obtained by taking
the truncated expectation of the prepared, already summed child actions. -/
theorem contractWordSeries_placedWordSeries_of_summable_mass {s : ℕ} {P : Fin (s + 1) → Type}
    (F : ∀ i, P i → TreeWords) (j : ℕ) (z : ℝ)
    (hchild : ∀ i, Summable fun p => (F i p).weightMass)
    (hparent : Summable fun p : ∀ i, P i => (contractChildren j z (fun i => F i (p i))).weightMass)
    (w : WordShape) :
    contractWordSeries j z (fun i => placedWordSeries (F i)) w =
      ∑' p : ∀ i, P i, (contractChildren j z (fun i => F i (p i))).read (wordCoordinate w) := by
  classical
  let e := childOccurrenceEquiv F
  let f := wordCoordinate w
  let M (p : ∀ i, P i) (k : ∀ i, Fin (F i (p i)).length) i := (F i (p i)).get (k i)
  let g (k : ∀ i, PlacedWordOccurrence (F i)) :=
    (∏ i, (placedOccurrenceWord (F i) (k i)).2.weight) *
      contractWordTest j z f (fun i => wordShape (placedOccurrenceWord (F i) (k i)))
  have he (p : ∀ i, P i) (k : ∀ i, Fin (F i (p i)).length) :
      g (e ⟨p, k⟩) = (contractWordTuple j z (M p k)).read f :=
    (contractWordTuple_read j z (M p k) f).symm
  have hnorm : Summable fun k => ‖g k‖ := by
    apply e.summable_iff.mp
    apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).2
    refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype]
    refine hparent.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_
    intro p
    change _ ≤ (contractChildren j z (fun i => F i (p i))).sumWords (fun V => ‖V.2.weight‖)
    rw [contractChildren_sumWords]
    exact Finset.sum_le_sum fun k _ => by
      rw [he p k]
      exact norm_read_coordinate_le _ _
  have hc := hasSum_sumWordCoefficients_multilinear_of_summable_norm
    (fun i => wordShape ∘ placedOccurrenceWord (F i)) (fun i k => (placedOccurrenceWord (F i) k).2.weight)
    (contractWordTest j z f) (fun i => norm_placedWordSeries_summable _ (hchild i)) hnorm
  change _ = ∑' p : ∀ i, P i, (contractChildren j z (fun i => F i (p i))).read f
  rw [show contractWordSeries j z (fun i => placedWordSeries (F i)) w = ∑' k, g k from hc.tsum_eq,
    ← e.tsum_eq g, (hnorm.comp_injective e.injective).of_norm.tsum_sigma]
  apply tsum_congr
  intro p
  rw [tsum_fintype, contractChildren_read]
  exact Finset.sum_congr rfl fun k _ => he p k

end TiltedIsing.Impl.Reference.GMT17Printed
