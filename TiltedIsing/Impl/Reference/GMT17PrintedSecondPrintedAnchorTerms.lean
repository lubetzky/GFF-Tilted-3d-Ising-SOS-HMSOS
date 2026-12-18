-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRegrouping
import Mathlib.Tactic

/-! # Individual resolved terms at the printed parent anchors -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- A resolved child point word relative to its printed endpoint anchor. -/
def secondCompletePrintedChildWord (m : ℕ) (t : SecondCompleteChildIndex m) :
    Fin (2 * (m + 1)) → Leg :=
  translateResolvedWord (secondCompleteChildWord m t) (secondCompletePrintedChildOffset m t)

/-- Put the retained-anchor phase into the coefficient of the word at
its original printed anchor. -/
noncomputable def secondCompletePrintedChildCoefficient (a w z : ℝ) (m : ℕ)
    (t : SecondCompleteChildIndex m) : ℂ :=
  secondCompleteChildCoefficient a w z m t *
    ∏ j, fermiPhase (secondCompleteChildWord m t j).2 (secondCompletePrintedChildOffset m t)

/-- Use the anchor shift of each resolved word to encode an original
printed relative translation in the complete relative index. -/
def secondCompleteRelativeOfPrinted {n d : ℕ} {degree : Fin (n + 1) → ℕ}
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (x : Fin n → Position)
    (t : ∀ i, SecondCompleteChildIndex (degree i)) : SecondCompleteRelativeIndex n d :=
  ⟨degree, e, secondParentChildShift (fun i => secondCompletePrintedChildOffset (degree i) (t i)) x, t⟩

/-- Recover the projected words at the original relative placements,
including the translated anchor of each retained embedding. -/
theorem secondCompletePrintedLegs_of_relativeOfPrinted {n d : ℕ} {degree : Fin (n + 1) → ℕ}
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (x : Fin n → Position)
    (t : ∀ i, SecondCompleteChildIndex (degree i)) :
    secondCompletePrintedLegs (secondCompleteRelativeOfPrinted e x t) =
      secondParentPlacedLegs (fun b => secondCompletePrintedChildWord (degree b.1) (t b.1) b.2) x := by
  let δ (i : Fin (n + 1)) := secondCompletePrintedChildOffset (degree i) (t i)
  let u (b : PlaneSlot degree) := secondCompletePrintedChildWord (degree b.1) (t b.1) b.2
  change secondParentPlacedLegs u ((secondParentChildShift δ).symm (secondParentChildShift δ x)) =
    secondParentPlacedLegs u x
  rw [Equiv.symm_apply_apply]

/-- The resolved placement symbol has the printed-anchor coefficient
of each projected child, the phase of its relative translation, and
the same ordered signed contraction with the parent factorial. -/
theorem secondCompletePrintedSymbol_of_relativeOfPrinted (a w z : ℝ) {n d : ℕ}
    {degree : Fin (n + 1) → ℕ}
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (x : Fin n → Position)
    (t : ∀ i, SecondCompleteChildIndex (degree i))
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let U (b : PlaneSlot degree) := secondCompletePrintedChildWord (degree b.1) (t b.1) b.2
    secondCompletePrintedSymbol a w z (secondCompleteRelativeOfPrinted e x t) c k =
      ((n + 1).factorial : ℂ)⁻¹ *
        (∏ i, secondCompletePrintedChildCoefficient a w z (degree i) (t i) *
          ∏ j, fermiPhase (U ⟨i, j⟩).2 (Fin.cases 0 x i)) *
        parentOrderedSymbol (dressedLine 1 z)
          (fun b => planeFieldAt (secondParentPlacedLegs U x b)) e c k := by
  intro U
  let u (i : Fin (n + 1)) := secondCompleteChildWord (degree i) (t i)
  let δ (i : Fin (n + 1)) := secondCompletePrintedChildOffset (degree i) (t i)
  let I := secondCompleteRelativeOfPrinted e x t
  let v := secondCompletePrintedLegs I
  have hv : v = secondParentPlacedLegs U x := secondCompletePrintedLegs_of_relativeOfPrinted e x t
  have hphase (i : Fin (n + 1)) (j : Fin (2 * (degree i + 1))) :
      fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1 / fermiPhase (u i j).2 (u i j).1 =
        fermiPhase (u i j).2 (δ i) * fermiPhase (u i j).2 (Fin.cases 0 x i) := by
    rw [hv]
    change fermiPhase (u i j).2 ((u i j).1 + δ i + Fin.cases 0 x i) /
      fermiPhase (u i j).2 (u i j).1 = _
    rw [fermiPhase_add, fermiPhase_add, mul_assoc, mul_comm (fermiPhase (u i j).2 (u i j).1),
      mul_div_cancel_right₀ _ (show fermiPhase (u i j).2 (u i j).1 ≠ 0 from Complex.exp_ne_zero _)]
  have hprod : (∏ i, secondCompleteChildCoefficient a w z (degree i) (t i) *
      ∏ j, fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1 / fermiPhase (u i j).2 (u i j).1) =
      ∏ i, secondCompletePrintedChildCoefficient a w z (degree i) (t i) *
        ∏ j, fermiPhase (U ⟨i, j⟩).2 (Fin.cases 0 x i) := by
    apply Finset.prod_congr rfl
    intro i _
    have hj : (∏ j : Fin (2 * (degree i + 1)),
        fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1 / fermiPhase (u i j).2 (u i j).1) =
        (∏ j, fermiPhase (u i j).2 (δ i)) * ∏ j, fermiPhase (u i j).2 (Fin.cases 0 x i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun j _ => hphase i j)
    exact (congrArg (secondCompleteChildCoefficient a w z (degree i) (t i) * ·) hj).trans
      (mul_assoc _ _ _).symm
  change ((n + 1).factorial : ℂ)⁻¹ * (∏ i, secondCompleteChildCoefficient a w z (degree i) (t i) *
    ∏ j, fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1 / fermiPhase (u i j).2 (u i j).1) *
    parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (v b)) e c k = _
  rw [hprod, hv]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
