-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicProposition
public import TiltedIsing.Impl.Sos.HistoryScales

/-!
# The marked six-class witness family

§4.1.3 [`sec:hmsos-rg-verification`] defines a family of patterns, with representations
existentially quantified: two different presentations of the same pattern
do not create two members. The geometric constants are fixed parameters.

The remainder budget is fixed as C(dβ + Lβ/Bβ), using the
representation of the fat coefficient patterns in the proof of Proposition 3.12 [`prop:mixed-envelopes`].
The coefficient-to-presentation bridge is separate from this definition.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

/-- §4.1 [`sec:history-image-law`], §4.1.3 [`sec:hmsos-rg-verification`]. Members are actual
connected quotient lozenge patterns of at least Bβ tiles admitting the
periodic six-class representation with the fixed enlarged constant C.
Connectivity and validity as a matching are fields of the presentation.
The family is a set of patterns, so duplicates are removed. -/
noncomputable def markedWitnessFamily (C β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  {W | Sos.historyBudget β ≤ W.card ∧
    ∃ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
      (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (Sos.historyRadius β)
        (C * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β))
        (C * Sos.historyRadius β ^ 2 / Sos.historyLength β) W.card root), p.tiles = W}

/-- Each marked witness is a connected matching of the required size.
No auxiliary representation is counted as a separate witness. -/
theorem markedWitnessFamily_properties {C β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    (hW : W ∈ markedWitnessFamily C β n Θ₁ Θ₂) :
    Sos.historyBudget β ≤ W.card ∧ TorusPatterns.IsLozengeMatching W ∧
      ((honeycombTorus n Θ₁ Θ₂).induce
        (TorusPatterns.lozengePatternSupport W : Set _)).Connected := by
  obtain ⟨hsize, root, p, hp⟩ := hW
  exact ⟨hsize, hp ▸ p.matching, hp ▸ p.connected⟩

/-- The same pattern remains a marked witness after enlarging the two
geometric budgets, as required by the fixed enlarged constants in §4.1.3 [`sec:hmsos-rg-verification`]. -/
theorem markedWitnessFamily_mono {C C' β : ℝ} {n Θ₁ Θ₂ : ℕ+} (hC : C ≤ C') (hβ : 0 ≤ β) :
    markedWitnessFamily C β n Θ₁ Θ₂ ⊆ markedWitnessFamily C' β n Θ₁ Θ₂ := by
  rintro W ⟨hsize, root, p, hp⟩
  have hδ : C * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β) ≤
      C' * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β) := by
    apply mul_le_mul_of_nonneg_right hC
    exact add_nonneg (Real.rpow_nonneg hβ _) (by
      unfold Sos.historyLength Sos.historyBudget
      positivity)
  have hκ : C * Sos.historyRadius β ^ 2 / Sos.historyLength β ≤
      C' * Sos.historyRadius β ^ 2 / Sos.historyLength β := by
    apply div_le_div_of_nonneg_right _ (by unfold Sos.historyLength; positivity)
    exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  exact ⟨hsize, root, p.mono hδ hκ, hp⟩

/-- Every geometric reconstruction witness supplied by the full periodic
proposition, at the history scales and above the minimum size, belongs
to the marked family (§4.1.3 [`sec:hmsos-rg-verification`]). -/
theorem PeriodicStackWitnessConclusion.mem_markedWitnessFamily
    {ι : Type*} [Fintype ι] {n Θ₁ Θ₂ : ℕ+} {C c β : ℝ}
    {φ : Set (HexVertex × HexVertex)} {T W : Finset (PeriodicTile n Θ₁ Θ₂)}
    {pieces : ι → StackCoverPiece}
    (h : PeriodicStackWitnessConclusion n Θ₁ Θ₂ C c
      (Sos.historyRadius β) (Sos.historyLength β) (Sos.historyBudget β) φ T W pieces)
    (hsize : Sos.historyBudget β ≤ W.card)
    (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2) :
    periodicTilePattern n Θ₁ Θ₂ W ∈ markedWitnessFamily C β n Θ₁ Θ₂ := by
  obtain ⟨root⟩ := h.connected.nonempty
  obtain ⟨p, hp, _, _, _⟩ := h.classes root.val root.property
  have hcard := periodicTilePattern_card n Θ₁ Θ₂ φ hφ M hM W h.in_tiling
  refine ⟨by simpa only [hcard] using hsize, root.val, ?_⟩
  rw [hcard]
  refine ⟨p.mono ?_ le_rfl, hp⟩
  have hd : 0 ≤ Sos.historyThinThreshold β := by
    unfold Sos.historyThinThreshold
    exact Real.rpow_nonneg hβ _
  rw [mul_div_assoc]
  nlinarith [mul_nonneg hC hd]

/-- Marked witness patterns with a prescribed minimum size and remainder scale. -/
noncomputable def markedWitnessFamilyAtBudget (C β B : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  {W | B ≤ W.card ∧
    ∃ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
      (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (Sos.historyRadius β)
        (C * (Sos.historyThinThreshold β + Sos.historyLength β / B))
        (C * Sos.historyRadius β ^ 2 / Sos.historyLength β) W.card root), p.tiles = W}

/-- The same pattern remains a marked witness after enlarging the two
geometric budgets, as required by the fixed enlarged constants in §4.1.3 [`sec:hmsos-rg-verification`]. -/
theorem markedWitnessFamilyAtBudget_mono {C C' β B : ℝ} {n Θ₁ Θ₂ : ℕ+} (hC : C ≤ C') (hβ : 0 ≤ β) (hB : 0 ≤ B) :
    markedWitnessFamilyAtBudget C β B n Θ₁ Θ₂ ⊆ markedWitnessFamilyAtBudget C' β B n Θ₁ Θ₂ := by
  rintro W ⟨hsize, root, p, hp⟩
  have hδ : C * (Sos.historyThinThreshold β + Sos.historyLength β / B) ≤
      C' * (Sos.historyThinThreshold β + Sos.historyLength β / B) := by
    apply mul_le_mul_of_nonneg_right hC
    exact add_nonneg (Real.rpow_nonneg hβ _) (div_nonneg (by unfold Sos.historyLength; positivity) hB)
  have hκ : C * Sos.historyRadius β ^ 2 / Sos.historyLength β ≤
      C' * Sos.historyRadius β ^ 2 / Sos.historyLength β := by
    apply div_le_div_of_nonneg_right _ (by unfold Sos.historyLength; positivity)
    exact mul_le_mul_of_nonneg_right hC (sq_nonneg _)
  exact ⟨hsize, root, p.mono hδ hκ, hp⟩

/-- Every geometric reconstruction witness supplied by the full periodic
proposition, at the history radius and length and any prescribed size budget, belongs
to the marked family (§4.1.3 [`sec:hmsos-rg-verification`]). -/
theorem PeriodicStackWitnessConclusion.mem_markedWitnessFamily_atBudget
    {ι : Type*} [Fintype ι] {n Θ₁ Θ₂ : ℕ+} {C c β B : ℝ}
    {φ : Set (HexVertex × HexVertex)} {T W : Finset (PeriodicTile n Θ₁ Θ₂)}
    {pieces : ι → StackCoverPiece}
    (h : PeriodicStackWitnessConclusion n Θ₁ Θ₂ C c
      (Sos.historyRadius β) (Sos.historyLength β) B φ T W pieces)
    (hsize : B ≤ W.card)
    (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2) :
    periodicTilePattern n Θ₁ Θ₂ W ∈ markedWitnessFamilyAtBudget C β B n Θ₁ Θ₂ := by
  obtain ⟨root⟩ := h.connected.nonempty
  obtain ⟨p, hp, _, _, _⟩ := h.classes root.val root.property
  have hcard := periodicTilePattern_card n Θ₁ Θ₂ φ hφ M hM W h.in_tiling
  refine ⟨by simpa only [hcard] using hsize, root.val, ?_⟩
  rw [hcard]
  refine ⟨p.mono ?_ le_rfl, hp⟩
  have hd : 0 ≤ Sos.historyThinThreshold β := by
    unfold Sos.historyThinThreshold
    exact Real.rpow_nonneg hβ _
  rw [mul_div_assoc]
  nlinarith [mul_nonneg hC hd]

/-- The source fat-pattern remainder dβ + CLβ/Bβ fits the marked
budget with the single enlarged constant max C 1 (the proof of Proposition 3.12 [`prop:mixed-envelopes`]; §4.1.3 [`sec:hmsos-rg-verification`]). This geometric bridge does not assume that geometric
fatness alone implies a six-class representation. -/
theorem mem_markedWitnessFamily_of_fatPresentation
    {C β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    (hsize : Sos.historyBudget β ≤ W.card) (hβ : 0 ≤ β)
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (Sos.historyRadius β)
      (Sos.historyThinThreshold β + C * Sos.historyLength β / Sos.historyBudget β)
      (C * Sos.historyRadius β ^ 2 / Sos.historyLength β) W.card root)
    (hp : p.tiles = W) :
    W ∈ markedWitnessFamily (max C 1) β n Θ₁ Θ₂ := by
  have hd : 0 ≤ Sos.historyThinThreshold β := by
    exact Real.rpow_nonneg hβ _
  have hq : 0 ≤ Sos.historyLength β / Sos.historyBudget β := by
    unfold Sos.historyLength Sos.historyBudget
    positivity
  have hδ : Sos.historyThinThreshold β + C * Sos.historyLength β / Sos.historyBudget β ≤
      max C 1 * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β) := by
    have h₁ := mul_le_mul_of_nonneg_right (le_max_right C 1) hd
    have h₂ := mul_le_mul_of_nonneg_right (le_max_left C 1) hq
    rw [mul_div_assoc]
    nlinarith
  have hκ : C * Sos.historyRadius β ^ 2 / Sos.historyLength β ≤
      max C 1 * Sos.historyRadius β ^ 2 / Sos.historyLength β := by
    apply div_le_div_of_nonneg_right _ (by unfold Sos.historyLength; positivity)
    exact mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg _)
  exact ⟨hsize, root, p.mono hδ hκ, hp⟩

end TiltedIsing.Impl.RG

/-!
## §4.1 [`sec:history-image-law`] ( definition)

```lean
noncomputable def markedWitnessFamily (C β : ℝ) (n Θ₁ Θ₂ : ℕ+):
 Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
 {W | Sos.historyBudget β ≤ W.card ∧
 ∃ (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
 (p: PeriodicSixUnionPresentation n Θ₁ Θ₂ (Sos.historyRadius β)
 (C * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β))
 (C * Sos.historyRadius β ^ 2 / Sos.historyLength β) W.card root), p.tiles = W}
```

* Each inverse temperature and period: `β`, `n Θ₁ Θ₂`.
* Fixed enlarged constant: `C`, before the geometric data.
* The pattern carrier: finite unordered edges of the quotient honeycomb.
* At least Bβ tiles: `Sos.historyBudget β ≤ W.card`.
* Six radius-Rβ ball cores with their tiling closures, an exceptional
 orientation budget and a remainder: `PeriodicSixUnionPresentation`.
* Remainder C(dβ + Lβ/Bβ), as ruled: the first presentation budget.
* Exceptional budget CRβ²/Lβ: the second presentation budget.
* Connected pattern: the presentation's `connected` field; matching
 validity and membership in a common reference tiling are also fields.
* Duplicates removed: the family is a `Set` of patterns; presentations
 and roots are existential, so multiple choices do not duplicate W.
* Geometric reconstruction-witness containment:
 `PeriodicStackWitnessConclusion.mem_markedWitnessFamily`.
* Fat coefficient representation budget dβ + CLβ/Bβ is absorbed by
 the fixed enlargement max C 1:
 `mem_markedWitnessFamily_of_fatPresentation`.

Completion boundary: the definition and both geometric budget-transfer
lemmas compile. This is NOT a claim that the full source node's actual
nonzero fat-coefficient containment has been proved. That requires
constructing its six-class presentation from its mixed-coefficient
summand (`prop:mixed-envelopes#simultaneous-six-class`, the proof of Proposition 3.12 [`prop:mixed-envelopes`]).
No declaration of that result or of the mixed fat coefficient exists in
the available sources. The helper expressly takes a presentation and is
named `_of_fatPresentation`; it does not replace that source result.

The hypotheses β ≥ 0 and C ≥ 0 in budget-transfer helpers express the
source's admissible inverse-temperature and geometric-constant range.
-/
