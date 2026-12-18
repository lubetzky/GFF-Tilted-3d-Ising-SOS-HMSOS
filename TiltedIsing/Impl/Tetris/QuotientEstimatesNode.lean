-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientPositiveBudget
public import TiltedIsing.Impl.Tetris.QuotientFiberSummability

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The quotient local counts, exact-excess lower bound, correct-count estimate, activity
estimate, rooted-support count, and positive partition bound of
`lem:quotient-one-step#quotient-estimates` (the proof of Lemma 2.15 [`lem:quotient-one-step`]).

```lean
theorem quotientOneStep_estimates_node:
 (∀ (Q: FiniteTransverseQuotient) (h: QuotientPeriodicHeight Q)
 (D: Finset (TransverseQuotientSites Q)) (E: ℕ),
 ∀ s: QuotientDefectPreimages Q h (D: Set (TransverseQuotientSites Q)) E,
 (quotientAffectedVertices Q D).card ≤ 4 * D.card ∧
 2 * D.card ≤ E ∧
 (∑ v ∈ quotientAffectedVertices Q D, quotientLocalDotCount s.1.1 Q v) ≤ 12 * E ∧
 (∑ v ∈ quotientAffectedVertices Q D, quotientLocalArrowCount s.1.1 Q v) ≤
 2 * quotientReferenceArrowCount Q h D + 2 * E) ∧
 (∀ (Q: FiniteTransverseQuotient) (h: QuotientPeriodicHeight Q)
 (D: Finset (TransverseQuotientSites Q)) (E: ℕ), 2 * D.card ≤ E →
 Nat.card (QuotientDefectPreimages Q h (D: Set (TransverseQuotientSites Q)) E) ≤
 2 ^ (53 * E) * Nat.choose
 (2 * quotientReferenceArrowCount Q h D + 16 * E) (16 * E)) ∧
 (∀ (Q: FiniteTransverseQuotient) (W: Finset (TransverseQuotientSites Q)) (m: ℕ),
 (quotientAllowedDefectSupports Q W m).ncard ≤ W.card * 64 ^ m) ∧
 (∃ βₐ : ℝ, ∀ (β : ℝ) (Q: FiniteTransverseQuotient)
 (h: QuotientPeriodicHeight Q) (D: Finset (TransverseQuotientSites Q)),
 βₐ ≤ β →
 quotientDefectActivity β Q h (D: Set (TransverseQuotientSites Q)) ≤
 ENNReal.ofReal
 (2 * Real.exp (2 * Real.exp (-β / 64) *
 (quotientReferenceArrowCount Q h D: ℝ) - β * (D.card: ℝ)))) ∧
 (∃ C βₚ : ℝ, 0 < C ∧ ∀ (β : ℝ) (Q: FiniteTransverseQuotient)
 (h: QuotientPeriodicHeight Q) (W: Finset (QuotientReferencePlaquette Q h)),
 βₚ ≤ β →
 quotientReferenceBudgetSum β Q h W ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (W.card: ℝ)))
```
* `Q`, `h`, `D`, `E`, and `s` quantify over every prescribed-offset quotient, support, excess,
 and actual one-step preimage; the local factors retain directional incidences.
* The first conjunct gives at most four affected vertices per supported square, excess at least
 twice support size, and the source dot and arrow incidence totals.
* The second conjunct is the multiplicity and decoration count from the quotient diagram
 encoding, with the source binomial factors.
* The third conjunct is the `64^m` rooted connected-support count.
* The fourth conjunct is the actual excess-weighted defect-activity estimate for sufficiently
 large `β`.
* The final conjunct is the compatible-family partition bound with constants independent of the
 finite-index subgroup and offset homomorphism.
-/
theorem quotientOneStep_estimates_node :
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
          ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (W.card : ℝ)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q h D E s
    have hsupport : quotientFiberDefectSupportFinset Q h s.1 = D := by
      apply Finset.coe_injective
      simpa [quotientFiberDefectSupportFinset] using s.2.1
    have hmin := quotientFiberExcess_ge_two_card Q h s.1
    rw [hsupport, s.2.2] at hmin
    exact ⟨quotientAffectedVertices_card_le Q D, hmin,
      quotientLocalDotCount_sum_le Q h D E s,
      quotientLocalArrowCount_sum_le_sourceBound Q h D E s⟩
  · intro Q h D E hE
    exact quotientPreimageCount_le Q h D E hE
  · intro Q W m
    exact quotientSupportCount Q W m
  · obtain ⟨βₐ, hactivity⟩ := quotientActivities_allSupports
    refine ⟨βₐ, ?_⟩
    intro β Q h D hβ
    exact hactivity β Q h D hβ
  · obtain ⟨C, βₚ, hC, hbudget⟩ := quotientReferenceBudget_positive
    refine ⟨C, βₚ, hC, ?_⟩
    intro β Q h W hβ
    exact hbudget Q h W β hβ

end TiltedIsing.Impl.Tetris

end
