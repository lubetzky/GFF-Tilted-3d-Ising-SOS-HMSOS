-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelWickNormalization
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
public import TiltedIsing.Impl.RG.ShortMemorySpatialMultiplicity

import TiltedIsing.Impl.RG.JetKernelOneStepHistoryIncidence
import Mathlib.Tactic

/-! # Actual Wick histories as distinct labels of one spanning tree -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- For a fixed ordered spanning tree, record its selected black and
white slots as one injection into the complete contracted word.
The slots, including those at coincident sites, remain distinct. -/
@[expose] noncomputable def wickHistoryOccurrenceLabel {q r : ℕ}
    (h : ContractionHistory q r) : Fin (r + r) ↪ Fin (q + q) :=
  finSumFinEquiv.symm.toEmbedding.trans
    (((jetKernelOneStepHistoryBlackEmbedding h).sumMap
      (jetKernelOneStepHistoryWhiteEmbedding h)).trans finSumFinEquiv.toEmbedding)

/-- Distinct deletion histories have distinct selected-slot labels. -/
theorem wickHistoryOccurrenceLabel_injective {q r : ℕ} :
    Function.Injective (@wickHistoryOccurrenceLabel q r) := by
  intro h h' he
  have hh (i : Fin r ⊕ Fin r) :
      ((jetKernelOneStepHistoryBlackEmbedding h).sumMap (jetKernelOneStepHistoryWhiteEmbedding h)) i =
        ((jetKernelOneStepHistoryBlackEmbedding h').sumMap (jetKernelOneStepHistoryWhiteEmbedding h')) i := by
    apply (finSumFinEquiv (m := q) (n := q)).injective
    have hv := congrArg (fun e : Fin (r + r) ↪ Fin (q + q) => e (finSumFinEquiv i)) he
    simpa only [wickHistoryOccurrenceLabel, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.symm_apply_apply] using hv
  apply jetKernelOneStep_history_embeddings_injective
  apply Prod.ext <;> apply Function.Embedding.ext <;> intro i
  · exact Sum.inl.inj (hh (Sum.inl i))
  · exact Sum.inr.inj (hh (Sum.inr i))

/-- The compatible histories themselves provide the finite label set
for the occurrence-factorial theorem, without collapsing any
color or position coincidences. -/
@[expose] noncomputable def wickHistoryOccurrenceLabels {q r : ℕ}
    (S : Finset (ContractionHistory q r)) : Finset (Fin (r + r) ↪ Fin (q + q)) :=
  S.map ⟨wickHistoryOccurrenceLabel, wickHistoryOccurrenceLabel_injective⟩

/-- Reindex an arbitrary compatible history family by its occurrence
injections. The inverse recovers the full signed history. -/
noncomputable def wickHistoryOccurrenceEquiv {q r : ℕ}
    (S : Finset (ContractionHistory q r)) : S ≃ wickHistoryOccurrenceLabels S :=
  S.equivMap ⟨wickHistoryOccurrenceLabel, wickHistoryOccurrenceLabel_injective⟩

/-- Exact normalized mass transport for the history labels of one
spanning tree. For the application, `S` is the set of compatible
contraction histories of this particular tree. -/
theorem wickHistory_sum_eq_occurrenceLabels {q r : ℕ}
    (S : Finset (ContractionHistory q r)) (mass : (Fin (r + r) ↪ Fin (q + q)) → ℝ) :
    (∑ h ∈ S, ((q + q - (r + r)).factorial : ℝ) / ((q + q).factorial : ℝ) *
      mass (wickHistoryOccurrenceLabel h)) =
    ∑ label ∈ wickHistoryOccurrenceLabels S,
      ((q + q - (r + r)).factorial : ℝ) / ((q + q).factorial : ℝ) * mass label :=
  (Finset.sum_map S ⟨wickHistoryOccurrenceLabel, wickHistoryOccurrenceLabel_injective⟩
    (fun label => ((q + q - (r + r)).factorial : ℝ) / ((q + q).factorial : ℝ) *
      mass label)).symm

/-- In the actual Wick family the factorial-normalized count of
compatible histories of one fixed selected spanning tree is at most one.
No summation over spanning trees or color data is performed here. -/
theorem wickHistory_normalized_compatible_count_le {q n r : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (T : Finset (ForestPair (Fin (r + 1))))
    (hr : T.toList.length ≤ q) :
    (∑ _h ∈ compatibleContractionHistories T.toList d.blackVertex d.whiteVertex,
      ((q + q - (T.toList.length + T.toList.length)).factorial : ℝ) /
        ((q + q).factorial : ℝ)) ≤ 1 := by
  let S := compatibleContractionHistories T.toList d.blackVertex d.whiteVertex
  have h := wickHistory_sum_eq_occurrenceLabels S (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  exact shortMemory_restricted_occurrence_normalized _ _ (by omega) _

/-- Reindex positive masses that are originally evaluated on the actual
compatible histories, without identifying any two histories. -/
theorem wickHistoryOccurrenceEquiv_sum {q r : ℕ}
    (S : Finset (ContractionHistory q r)) (M : Type*) [AddCommMonoid M]
    (mass : S → M) :
    (∑ label : wickHistoryOccurrenceLabels S, mass ((wickHistoryOccurrenceEquiv S).symm label)) =
      ∑ h : S, mass h :=
  Equiv.sum_comp (wickHistoryOccurrenceEquiv S).symm mass

end TiltedIsing.Impl.RG.Packet3
