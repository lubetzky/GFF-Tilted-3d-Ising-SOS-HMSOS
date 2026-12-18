-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRepin
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPointFubini
import TiltedIsing.Impl.Reference.GMT17NativeBareReadout
import Mathlib.Tactic

/-! # Moving resolved projections into the ordered parent Wick coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native

private theorem projectedPhase_mul_relativePhase {n : ℕ}
    (u : Fin n → Leg) (x : Position) :
    (∏ i, fermiPhase (u i).2 ((u i).1 + x)) =
      (∏ i, fermiPhase (u i).2 (u i).1) * ∏ i, fermiPhase (u i).2 x := by
  simp only [fermiPhase_add, Finset.prod_mul_distrib]

/-- Restore the parent fields after pinning the first selected field. -/
noncomputable def secondParentWickIndex {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (v : PlaneSlot degree → Leg) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
    SecondParentDatum d :=
  let V := parentRootedLegs v e
  ⟨s, ⟨planeTopContourOutput (V, e), sub_self _⟩, planeTopContourWick (V, e)⟩

/-- The rooted Wick datum of a resolved parent retains the ordered
selection and all fast positions. This equality isolates the pure
parent factor before multiplying the resolved child coefficients. -/
theorem secondParentWickIndex_symbol_of_one {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (v : PlaneSlot degree → Leg)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (z : ℝ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)) :
    let k := torusConservingMomenta c p
    ((s + 1).factorial : ℂ)⁻¹ *
      (∏ i, ∏ j : Fin (2 * (degree i + 1)), fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1) *
      parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (v b)) e c k =
    secondOrderedWickSymbol (fun _ _ => 1) z c (secondParentWickIndex (s := s) (d := d) v e) k := by
  intro k
  let K : PlaneKernel := fun _ _ => 1
  have hK : PlaneTranslationInvariant K := fun _ _ _ => rfl
  simpa only [secondParentWickIndex, K, one_mul] using
    parentOrderedSymbol_eq_secondOrderedWickSymbol K hK z v e c p

/-- The raw phase of a moved child factors into its phase at the
resolved word and the common translation phase of its colors. -/
theorem secondProjectedParent_phase_factor {s : ℕ} (degree : Fin (s + 1) → ℕ)
    (u : PlaneSlot degree → Leg) (x : Fin s → Position) (i : Fin (s + 1)) :
    let v := secondParentPlacedLegs (s := s) (degree := degree) u x
    (∏ j : Fin (2 * (degree i + 1)), fermiPhase (v ⟨i, j⟩).2 (v ⟨i, j⟩).1) =
      (∏ j : Fin (2 * (degree i + 1)), fermiPhase (u ⟨i, j⟩).2 (u ⟨i, j⟩).1) *
        ∏ j : Fin (2 * (degree i + 1)), fermiPhase (u ⟨i, j⟩).2 (Fin.cases 0 x i) := by
  intro v
  let f (j : Fin (2 * (degree i + 1))) := u ⟨i, j⟩
  let t : Position := Fin.cases 0 x i
  change (∏ j, fermiPhase (f j).2 ((f j).1 + t)) =
    (∏ j, fermiPhase (f j).2 (f j).1) * ∏ j, fermiPhase (f j).2 t
  exact projectedPhase_mul_relativePhase f t

/-- Recover each ordered child field of the rooted parent Wick datum.
The change of origin is common to both internal and retained fields. -/
theorem secondParentWickIndex_inputWord {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (v : PlaneSlot degree → Leg) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (i : Fin (s + 1)) :
    secondParentInputWord (secondParentWickIndex (s := s) (d := d) v e) i =
      fun j => parentRootedLegs v e ⟨i, j⟩ := by
  let u := parentRootedLegs v e
  let D := planeTopContourWick (u, e)
  let w := planeTopContourOutput (u, e)
  have h := planeTopContourWick_restore (u, e)
  funext j
  change planeDatumLeg D w ⟨i, j⟩ = u ⟨i, j⟩
  exact congrFun h ⟨i, j⟩

end TiltedIsing.Impl.Reference.GMT17Printed
