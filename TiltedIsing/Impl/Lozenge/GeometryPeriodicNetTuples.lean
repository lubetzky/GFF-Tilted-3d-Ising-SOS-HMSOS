-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetAnimals

/-!
# Decoding periodic support tuples

The exact combinatorial encoding used in the proof of Lemma 3.9 [`lem:periodic-unions`]. This file counts the supports themselves, with the recorded
animal and fine-cell set existential rather than counted with multiplicity.
The geometric size budgets remain separate obligations.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- Mixed cells of a tuple on a recorded shape, §3.1.2 [`sec:fattening`],
transported to the net in the proof of Lemma 3.9 [`lem:periodic-unions`]. -/
noncomputable def FlatTorusNet.tupleFineCells {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l)
    (P : Finset (FlatDiagonalTorus n Θ₁ Θ₂))
    (V : Fin 7 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :
    Finset (FlatDiagonalTorus n Θ₁ Θ₂) := by
  classical
  exact P.filter fun c => ∃ i, N.supportLabel (V i) c = 2

/-- Actual seven-tuples satisfying specified cell and fine-triangle
budgets. This is a combinatorial helper carrier, not the geometric source
family: deriving these budgets from the ball-union hypotheses is separate. -/
noncomputable def FlatTorusNet.BudgetedTuples {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (root : N.centers) (M K : ℕ) : Type := by
  classical
  exact {V : Fin 7 → Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) //
    ∃ P : N.animalShapes root M,
      (∀ i, V i ⊆ (by classical exact (P.val.image Subtype.val).biUnion N.cellTriangles)) ∧
      ((N.tupleFineCells (by classical exact P.val.image Subtype.val) V).biUnion
        N.cellTriangles).card ≤ K}

/-- A budgeted actual tuple has an exact variable-shape code. No choice of
presentation is included in the value being encoded (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.budgetedTuple_has_code {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (root : N.centers) (M K : ℕ)
    (V : N.BudgetedTuples root M K) :
    ∃ c : N.animalSupportCodes root M K, ∀ i, (c.2.2 i).val = V.val i := by
  classical
  obtain ⟨P, hcover, hbudget⟩ := V.property
  let S := P.val.image Subtype.val
  let Q := N.tupleFineCells S V.val
  have hQS : Q ⊆ S := Finset.filter_subset _ _
  let q : N.fineCellSets S K := ⟨⟨Q, Finset.mem_powerset.mpr hQS⟩, hbudget⟩
  let hs (i : Fin 7) : N.Supported S (Q.biUnion N.cellTriangles) := by
    refine ⟨V.val i, hcover i, ?_⟩
    intro c hc hmix v hv
    have hcQ : c ∈ Q := Finset.mem_filter.mpr ⟨hc, i, hmix⟩
    exact Finset.mem_biUnion.mpr ⟨c, hcQ, hv⟩
  exact ⟨⟨P, q, hs⟩, fun _ => rfl⟩

/-- Choose an exact code of an actual tuple. The code's geometry witnesses
may vary, but decoding always recovers the same tuple. -/
noncomputable def FlatTorusNet.budgetedTupleCode {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (root : N.centers) (M K : ℕ)
    (V : N.BudgetedTuples root M K) : N.animalSupportCodes root M K :=
  (N.budgetedTuple_has_code root M K V).choose

/-- Different actual tuples receive different codes, even if they possess
multiple shapes or presentations (the proof of Lemma 3.9 [`lem:periodic-unions`]). -/
theorem FlatTorusNet.budgetedTupleCode_injective {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (root : N.centers) (M K : ℕ) :
    Function.Injective (N.budgetedTupleCode root M K) := by
  intro V W h
  apply Subtype.ext
  funext i
  have hV := (N.budgetedTuple_has_code root M K V).choose_spec i
  have hW := (N.budgetedTuple_has_code root M K W).choose_spec i
  change ((N.budgetedTupleCode root M K V).2.2 i).val = V.val i at hV
  change ((N.budgetedTupleCode root M K W).2.2 i).val = W.val i at hW
  rw [h] at hV
  exact hV.symm.trans hW

/-- The support tuples, rather than their certificates, obey the uniform
animal/fine-information count. This conditional budget lemma is not a
source-node declaration. -/
theorem FlatTorusNet.budgetedTuples_count_of_budgets {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l) (root : N.centers) (M K : ℕ) :
    Finite (N.BudgetedTuples root M K) ∧
      Nat.card (N.BudgetedTuples root M K) ≤ 21003948 ^ M * 128 ^ K := by
  have hi := N.budgetedTupleCode_injective root M K
  exact ⟨Finite.of_injective _ hi,
    (Nat.card_le_card_of_injective _ hi).trans (N.animalSupportCodes_card_le hl root M K)⟩

end TiltedIsing.Impl.Lozenge
