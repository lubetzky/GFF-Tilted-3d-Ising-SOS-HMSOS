-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientInjectivityNode
public import TiltedIsing.Impl.Tetris.QuotientEstimatesNode
public import TiltedIsing.Impl.Tetris.QuotientTruncationNode

@[expose] public section

open Filter Topology

namespace TiltedIsing.Impl.Tetris

/-- The full insertion, deletion, and reconstruction statement used as the first clause of the
quotient one-step node (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
abbrev QuotientOneStepInjectivityStatement : Prop :=
  ∀ {k : ℕ} (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q))
    (hconnected : ∀ i,
      ((quotientSupportGraph Q).induce (D i : Set (TransverseQuotientSites Q))).Connected)
    (hsep : QuotientPairwiseSeparatedSupports Q D),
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
      toDecoratedDotArrow σ hσ.1 = toDecoratedDotArrow τ hτ.1 → σ = τ)

/-- The full estimates statement used as the second clause of the quotient one-step node
(the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
abbrev QuotientOneStepEstimatesStatement : Prop :=
  (∀ (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Finset (TransverseQuotientSites Q)) (E : ℕ),
    ∀ s : QuotientDefectPreimages Q h (D : Set (TransverseQuotientSites Q)) E,
      (quotientAffectedVertices Q D).card ≤ 4 * D.card ∧
      2 * D.card ≤ E ∧
      (∑ v ∈ quotientAffectedVertices Q D, quotientLocalDotCount s.1.1 Q v) ≤ 12 * E ∧
      (∑ v ∈ quotientAffectedVertices Q D, quotientLocalArrowCount s.1.1 Q v) ≤
        2 * quotientReferenceArrowCount Q h D + 2 * E) ∧
  (∀ (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Finset (TransverseQuotientSites Q)) (E : ℕ), 2 * D.card ≤ E →
      Nat.card (QuotientDefectPreimages Q h (D : Set (TransverseQuotientSites Q)) E) ≤
        2 ^ (53 * E) * Nat.choose
          (2 * quotientReferenceArrowCount Q h D + 16 * E) (16 * E)) ∧
  (∀ (Q : FiniteTransverseQuotient) (W : Finset (TransverseQuotientSites Q)) (m : ℕ),
    (quotientAllowedDefectSupports Q W m).ncard ≤ W.card * 64 ^ m) ∧
  (∃ βₐ : ℝ, ∀ (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Finset (TransverseQuotientSites Q)),
    βₐ ≤ β →
      quotientDefectActivity β Q h (D : Set (TransverseQuotientSites Q)) ≤
        ENNReal.ofReal
          (2 * Real.exp (2 * Real.exp (-β / 64) *
            (quotientReferenceArrowCount Q h D : ℝ) - β * (D.card : ℝ)))) ∧
  (∃ C βₚ : ℝ, 0 < C ∧ ∀ (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (W : Finset (QuotientReferencePlaquette Q h)),
    βₚ ≤ β →
      quotientReferenceBudgetSum β Q h W ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (W.card : ℝ))))

/-- The actual fiber cutoff identity and total-variation limit used as the final clause of the
quotient one-step node (the proof of Lemma 2.15 [`lem:quotient-one-step`]). -/
abbrev QuotientOneStepTruncationStatement : Prop :=
  ∃ β₀ : ℝ, ∀ (β : ℝ) (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q), β₀ ≤ β →
    (∀ J, quotientCutoffTV (quotientFiberBoltzmannWeight β Q h)
        ((quotientOneStepFiber_cutoffs Q h).sets J) =
      quotientOmittedMass (quotientFiberBoltzmannWeight β Q h)
        ((quotientOneStepFiber_cutoffs Q h).sets J)) ∧
    Tendsto (fun J => quotientCutoffTV (quotientFiberBoltzmannWeight β Q h)
      ((quotientOneStepFiber_cutoffs Q h).sets J)) atTop (𝓝 0)

/-- The complete generic quotient one-step theorem: factorization and injectivity, the uniform
quotient estimates, and the actual-fiber total-variation truncation limit
(the proof of Lemma 2.15 [`lem:quotient-one-step`]).

```lean
theorem quotientOneStep_node:
 QuotientOneStepInjectivityStatement ∧
 QuotientOneStepEstimatesStatement ∧
 QuotientOneStepTruncationStatement
```
* The finite-index transverse period subgroup and its height-offset homomorphism occur in each
 component through `FiniteTransverseQuotient`; this carrier has no nonzero physical period
 parallel to the chosen sorting direction.
* “One may retain any coordinate monotonicities” appears in the first injectivity subclause's
 quantification over `j: Fin 3` and `AntitoneIn j (sosSpin h.1)`; plain insertion and deletion
 are stated alongside it without monotonicity assumptions.
* The quotient factorization, unique deletion, and reconstruction conclusions form the first
 component.
* The incidence, correct-count, actual-activity, rooted-support, and positive partition bounds
 with uniform constants are the second component; its constants are chosen outside all quotient
 quantifiers.
* The large-`β` cutoff identity and total-variation limit for each quotient fiber is the third
 component, with `J` quantified after the quotient and inverse temperature.
-/
theorem quotientOneStep_node :
    QuotientOneStepInjectivityStatement ∧
    QuotientOneStepEstimatesStatement ∧
    QuotientOneStepTruncationStatement := by
  exact ⟨quotientOneStep_injectivity_node,
    quotientOneStep_estimates_node, quotientOneStep_truncation_tv_node⟩

end TiltedIsing.Impl.Tetris

end
