-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialSupportBudget

/-! # Net and matching codes for merged partial patterns

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The support code ranges over all budgeted net tuples,
so it imposes no extendability of the merged pattern. Matching fibers
and their noncontractible-cycle bound are the ones.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical
local instance partialCodesVertexEq {L : AddSubgroup HexCoord} :
    DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- All actual net-support tuples with the source matching-size budgets. -/
abbrev PartialMarkedBudgetedSupports {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (root : N.centers) (M K : ℕ) (δ : ℝ) (s : ℕ) :=
  {V : N.BudgetedTuples root M K //
    (∑ i : Fin 6, ((V.val i.castSucc).card : ℝ)) ≤ 12*s ∧
      ((V.val 6).card : ℝ) ≤ 2*δ*s}

/-- Exact six-class matching fibers and remainder over unrestricted net
support tuples. Their decoded union is the actual pattern being counted. -/
abbrev PartialMarkedCombinedCodes {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (root : N.centers) (M K : ℕ) (δ κ : ℝ) (s : ℕ) :=
  Σ V : PartialMarkedBudgetedSupports N root M K δ s,
    Σ o : Fin 6 → Fin 3,
      PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o (fun i => V.val.val i.castSucc) ⌊κ*s⌋₊ ×
        PeriodicSupportMatching (V.val.val 6)

/-- Decode only the pattern, forgetting all choices of presentations. -/
def partialMarkedCombinedDecode {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    {N : FlatTorusNet n Θ₁ Θ₂ l} {root : N.centers} {M K : ℕ} {δ κ : ℝ} {s : ℕ}
    (c : PartialMarkedCombinedCodes N root M K δ κ s) :
    Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) :=
  (Finset.univ.biUnion fun i => periodicMatchingPattern (c.2.2.1.val i)) ∪
    periodicMatchingPattern c.2.2.2

/-- The matching counts apply to the enlarged support-code carrier. -/
theorem partialMarkedCombinedCodes_count {n Θ₁ Θ₂ : ℕ+} {l : ℝ}
    (N : FlatTorusNet n Θ₁ Θ₂ l) (hl : 0 < l) (root : N.centers)
    (M K : ℕ) (δ κ : ℝ) (s : ℕ)
    (hκ : 0 ≤ κ) (hκone : κ ≤ 1) :
    Finite (PartialMarkedCombinedCodes N root M K δ κ s) ∧
    (Nat.card (PartialMarkedCombinedCodes N root M K δ κ s) : ℝ) ≤
      Nat.card (N.BudgetedTuples root M K) * 729 *
        Real.exp (72 * sixUnionEntropy κ * s +
          24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s) := by
  classical
  letI := (N.budgetedTuples_count_of_budgets hl root M K).1
  letI : Finite (PartialMarkedBudgetedSupports N root M K δ s) := by
    unfold PartialMarkedBudgetedSupports
    infer_instance
  letI : Fintype (PartialMarkedBudgetedSupports N root M K δ s) := Fintype.ofFinite _
  have hfin : Finite (PartialMarkedCombinedCodes N root M K δ κ s) := by
    unfold PartialMarkedCombinedCodes
    infer_instance
  refine ⟨hfin, ?_⟩
  have hf (V : PartialMarkedBudgetedSupports N root M K δ s) (o : Fin 6 → Fin 3) :
      (Nat.card (PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o
        (fun i => V.val.val i.castSucc) ⌊κ * s⌋₊ × PeriodicSupportMatching (V.val.val 6)) : ℝ) ≤
        Real.exp (72 * sixUnionEntropy κ * s +
          24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s) := by
    rw [Nat.card_prod, Nat.cast_mul]
    calc
      _ ≤ Real.exp (72 * sixUnionEntropy κ * s +
          24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂) * Real.exp (6 * δ * s) :=
        mul_le_mul (periodicSixMatchingBudget_bound n Θ₁ Θ₂ o _ s hκ hκone V.property.1)
          (periodicRemainderBudget_bound _ s V.property.2) (by positivity) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  have hs : (Nat.card (PartialMarkedBudgetedSupports N root M K δ s) : ℝ) ≤
      Nat.card (N.BudgetedTuples root M K) := by
    exact_mod_cast Nat.card_le_card_of_injective
      (fun V : PartialMarkedBudgetedSupports N root M K δ s => V.val) Subtype.val_injective
  calc
    _ = ∑ V : PartialMarkedBudgetedSupports N root M K δ s,
        ∑ o : Fin 6 → Fin 3,
          (Nat.card (PeriodicBudgetedSixMatchings n Θ₁ Θ₂ o
            (fun i => V.val.val i.castSucc) ⌊κ * s⌋₊ × PeriodicSupportMatching (V.val.val 6)) : ℝ) := by
      simp only [PartialMarkedCombinedCodes, Nat.card_sigma, Nat.cast_sum]
    _ ≤ ∑ _V : PartialMarkedBudgetedSupports N root M K δ s,
        ∑ _o : Fin 6 → Fin 3,
          Real.exp (72 * sixUnionEntropy κ * s +
            24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s) :=
      Finset.sum_le_sum fun V _ => Finset.sum_le_sum fun o _ => hf V o
    _ = Nat.card (PartialMarkedBudgetedSupports N root M K δ s) * 729 *
        Real.exp (72 * sixUnionEntropy κ * s +
          24 * (s : ℝ) / flatTorusSystole n Θ₁ Θ₂ + 6 * δ * s) := by
      simp [Nat.card_eq_fintype_card, mul_assoc]
    _ ≤ _ := by gcongr

end
end TiltedIsing.Impl.RG

