-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientInjectivity

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The quotient insertion/deletion and reconstruction step of
`lem:quotient-one-step` (the proof of Lemma 2.15 [`lem:quotient-one-step`]). It states both
factorizations: the source's version retaining any chosen coordinate monotonicity, and the plain
version with no monotonicity premise.

```lean
theorem quotientOneStep_injectivity_node {k: ℕ} (Q: FiniteTransverseQuotient)
 (h: QuotientPeriodicHeight Q)
 (D: Fin k → Set (TransverseQuotientSites Q))
 (hconnected: ∀ i,
 ((quotientSupportGraph Q).induce (D i: Set (TransverseQuotientSites Q))).Connected)
 (hsep: QuotientPairwiseSeparatedSupports Q D):
 (∀ (j: Fin 3) (hbase: AntitoneIn j (sosSpin h.1)),
 (∀ I: Fin k → Cube → Bool,
 (∀ i, IsQuotientModification Q (I i) h (D i) ∧ AntitoneIn j (I i)) →
 IsQuotientModification Q (combineQuotientPatches Q h D I) h (⋃ i, D i) ∧
 AntitoneIn j (combineQuotientPatches Q h D I) ∧
 quotientPreimageExcessOn Q (combineQuotientPatches Q h D I) (⋃ i, D i) =
 ∑ i, quotientPreimageExcessOn Q (I i) (D i)) ∧
 (∀ σ : Cube → Bool,
 IsQuotientModification Q σ h (⋃ i, D i) → AntitoneIn j σ →
 ∃! I: Fin k → Cube → Bool,
 (∀ i, IsQuotientModification Q (I i) h (D i) ∧ AntitoneIn j (I i)) ∧
 combineQuotientPatches Q h D I = σ)) ∧
 (∀ I: Fin k → Cube → Bool,
 (∀ i, IsQuotientModification Q (I i) h (D i)) →
 IsQuotientModification Q (combineQuotientPatches Q h D I) h (⋃ i, D i) ∧
 quotientPreimageExcessOn Q (combineQuotientPatches Q h D I) (⋃ i, D i) =
 ∑ i, quotientPreimageExcessOn Q (I i) (D i)) ∧
 (∀ σ : Cube → Bool,
 IsQuotientModification Q σ h (⋃ i, D i) →
 ∃! I: Fin k → Cube → Bool,
 (∀ i, IsQuotientModification Q (I i) h (D i)) ∧
 combineQuotientPatches Q h D I = σ) ∧
 (∀ σ τ : Cube → Bool, IsQuotientPeriodicConfig Q σ →
 IsQuotientPeriodicConfig Q τ →
 (hσ : IsAdmissiblePreimage σ h.1) → (hτ : IsAdmissiblePreimage τ h.1) →
 toDecoratedDotArrow σ hσ.1 = toDecoratedDotArrow τ hτ.1 → σ = τ)
```
* `Q`, `h`, `D`, `hconnected`, and `hsep` specify the finite quotient, reference height,
 connected supports, and pairwise non-adjacency.
* The first clause retains any selected coordinate monotonicity for insertion and deletion.
* The next two clauses give insertion with exact excess additivity and unique deletion without
 monotonicity assumptions.
* The final clause says equal realizable decorated diagrams determine the interface; prescribed
 column charges remove the common height shift.
-/
theorem quotientOneStep_injectivity_node {k : ℕ} (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (hconnected : ∀ i,
      ((quotientSupportGraph Q).induce (D i : Set (TransverseQuotientSites Q))).Connected)
    (hsep : QuotientPairwiseSeparatedSupports Q D) :
    (∀ (j : Fin 3) (hbase : AntitoneIn j (sosSpin h.1)),
      (∀ I : Fin k → Cube → Bool,
        (∀ i, IsQuotientModification Q (I i) h (D i) ∧ AntitoneIn j (I i)) →
        IsQuotientModification Q (combineQuotientPatches Q h D I) h (⋃ i, D i) ∧
          AntitoneIn j (combineQuotientPatches Q h D I) ∧
          quotientPreimageExcessOn Q (combineQuotientPatches Q h D I) (⋃ i, D i) =
            ∑ i, quotientPreimageExcessOn Q (I i) (D i)) ∧
      (∀ σ : Cube → Bool,
        IsQuotientModification Q σ h (⋃ i, D i) → AntitoneIn j σ →
        ∃! I : Fin k → Cube → Bool,
          (∀ i, IsQuotientModification Q (I i) h (D i) ∧ AntitoneIn j (I i)) ∧
            combineQuotientPatches Q h D I = σ)) ∧
    (∀ I : Fin k → Cube → Bool,
      (∀ i, IsQuotientModification Q (I i) h (D i)) →
      IsQuotientModification Q (combineQuotientPatches Q h D I) h (⋃ i, D i) ∧
        quotientPreimageExcessOn Q (combineQuotientPatches Q h D I) (⋃ i, D i) =
          ∑ i, quotientPreimageExcessOn Q (I i) (D i)) ∧
    (∀ σ : Cube → Bool,
      IsQuotientModification Q σ h (⋃ i, D i) →
      ∃! I : Fin k → Cube → Bool,
        (∀ i, IsQuotientModification Q (I i) h (D i)) ∧
          combineQuotientPatches Q h D I = σ) ∧
    (∀ σ τ : Cube → Bool, IsQuotientPeriodicConfig Q σ →
      IsQuotientPeriodicConfig Q τ →
      (hσ : IsAdmissiblePreimage σ h.1) → (hτ : IsAdmissiblePreimage τ h.1) →
      toDecoratedDotArrow σ hσ.1 = toDecoratedDotArrow τ hτ.1 → σ = τ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hbase
    exact quotient_insertion_deletion_nb Q h D hconnected hsep j hbase
  · exact (quotient_insertion_deletion_plain Q h D hconnected hsep).1
  · exact (quotient_insertion_deletion_plain Q h D hconnected hsep).2
  · intro σ τ hσperiod hτperiod hσ hτ hdec
    exact quotientDecoration_injective Q h σ τ hσperiod hτperiod hσ hτ hdec

end TiltedIsing.Impl.Tetris

end
