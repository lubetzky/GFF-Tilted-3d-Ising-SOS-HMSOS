-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageSlotPhases
public import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import Mathlib.Tactic

/-! # The slot phases of one BBF summand (part of step (c))

In a BBF summand of the patch words (balanced choice, tree, history, labels), every
slot of every input occurs exactly once: as a row of the residual/line matrix (a
fast slot of colour `true`), as a column (a fast slot of colour `false`), or as an
external slot. The zero images of `torusFirstStep_projectedSummand_planarLift` carry
one unit phase per slot (`torusFirstStepSlotPhase`). Hence the product of the row,
column and external slot phases of a summand is the product over all slots of all
inputs, and by `torusFirstStep_slotPhase_prod_lift` it does not depend on the lifts
of the inputs (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], "multiplied by unit phases").

* `firstTreePatchWord_prod_label`: a product over the occurrences of the patch
  words is the product over inputs and slots of the two colours.
* `firstTreeRole_prod_slots`: a product over the occurrences splits into the
  fast black, fast white and external blocks of a balanced choice.
* `torusFirstStep_bbfSlotPhase_prod`: the slot phases of the rows, columns and
  external slots of a BBF summand multiply to `∏_v ∏_k slot(v,k,white)·slot(v,k,black)`
  at the zero lift.

These are proof-structure lemmas, not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge

/-- A product over the occurrences of the patch words is the product over
inputs and slots of the white-labelled and the black-labelled occurrence. -/
theorem firstTreePatchWord_prod_label {V : Type*} [Fintype V] [LinearOrder V] (n : V → ℕ)
    (f : FirstTreePatchLabel n → ℂ) :
    ∏ s, f (firstTreeInputSlotLabel (firstTreePatchWord n) s) =
      ∏ v, ∏ k : Fin (n v), f (⟨v, k⟩, true) * f (⟨v, k⟩, false) := by
  let words := firstTreePatchWord n
  let E := firstTreeInputSlotEnum words
  have h1 : ∏ s, f (firstTreeInputSlotLabel words s) =
      ∏ x : FirstTreeInputSlot words, f ((words x.1).get x.2) :=
    Fintype.prod_equiv E _ _ (fun s => rfl)
  rw [h1, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro v _
  have h2 : ∏ k : Fin (words v).length, f ((words v).get k) = ((words v).map f).prod := by
    rw [← Fin.prod_univ_fun_getElem (words v) f]
    rfl
  change ∏ k : Fin (words v).length, f ((words v).get k) = _
  rw [h2]
  simp only [words, firstTreePatchWord, List.map_append, List.prod_append, List.map_ofFn,
    List.prod_ofFn, Function.comp_def, Finset.prod_mul_distrib]

/-- A product over the occurrences splits into the fast black, fast white and
external blocks of a balanced role assignment. -/
theorem firstTreeRole_prod_slots {N : ℕ} (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (g : Fin N → ℂ) :
    (∏ i, g (firstTreeRoleBlackSlot role h i)) * (∏ j, g (firstTreeRoleWhiteSlot role h j)) *
        (∏ j, g (firstTreeRoleExternalSlot role h j)) = ∏ s, g s := by
  rw [← Fintype.prod_equiv (firstTreeBalancedRoleEnum role h) (fun x => g (firstTreeBalancedRoleEnum role h x)) g
    (fun _ => rfl), Fin.prod_univ_add, Fin.prod_univ_add]
  rfl

/-- A fast black occurrence of a choice has colour `true`; a fast white one has
colour `false`. -/
theorem firstTreeChoiceRole_fastBlack {N : ℕ} (colour : Fin N → Bool) (P : Finset (Fin N))
    (s : Fin N) (h : firstTreeChoiceRole colour P s = .fastBlack) : colour s = true := by
  unfold firstTreeChoiceRole at h
  split_ifs at h with h1 h2
  · exact h2

theorem firstTreeChoiceRole_fastWhite {N : ℕ} (colour : Fin N → Bool) (P : Finset (Fin N))
    (s : Fin N) (h : firstTreeChoiceRole colour P s = .fastWhite) : colour s = false := by
  unfold firstTreeChoiceRole at h
  split_ifs at h with h1 h2
  · exact Bool.eq_false_iff.mpr h2

/-- **The slot phases of one BBF summand.** For a balanced choice of the patch
words of inputs with supports `Sc v` lifted by `Z v`, the row phases (fast slots of
colour `true`), the column phases (fast slots of colour `false`) and the slot phases
of the external slots, in the form of `torusFirstStep_projectedSummand_planarLift`,
multiply to the product over all inputs and slots of the two slot phases at the
zero lift. -/
theorem torusFirstStep_bbfSlotPhase_prod (y : Fin 3 → ℂ) {r : ℕ} (n t : Fin (r + 1) → ℕ)
    (Sc : ∀ v, SelectedPatchSupport (n v) (t v)) (Z : Fin (r + 1) → HexCoord)
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))))
    (hbal : firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) P) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel (firstTreePatchWord n) j).2) P) .fastBlack) :
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let idx := firstTreePatchSlotIndex n
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    let rowIx (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleBlackSlot role hbal i)
    let colIx (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      idx (firstTreeRoleWhiteSlot role hbal j)
    let slot (j : Fin (firstTreeRoleCount role .external)) :=
      label (firstTreeRoleExternalSlot role hbal j)
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let gB (i : Fin (firstTreeRoleCount role .fastBlack)) :=
      (τ (R (((Sc (firstTreePatchEnum n (rowIx i)).1).translate
        (Z (firstTreePatchEnum n (rowIx i)).1)).white (firstTreePatchEnum n (rowIx i)).2)))⁻¹
    let gW (j : Fin (firstTreeRoleCount role .fastBlack)) :=
      τ (R (Z (firstTreePatchEnum n (colIx j)).1)) *
        torusFirstStepProjectedColumnPhase y (Sc (firstTreePatchEnum n (colIx j)).1)
          (firstTreePatchEnum n (colIx j)).2
    let ext (j : Fin (firstTreeRoleCount role .external)) :=
      torusFirstStepSlotPhase y (Sc (slot j).1.1) (Z (slot j).1.1) (slot j).1.2 (slot j).2
    (∏ i, gB i) * (∏ j, gW j) * (∏ j, ext j) =
      ∏ v, ∏ k, torusFirstStepSlotPhase y (Sc v) 0 k true *
        torusFirstStepSlotPhase y (Sc v) 0 k false := by
  intro label idx role rowIx colIx slot τ R gB gW ext
  let slotFn (x : FirstTreePatchLabel n) : ℂ :=
    torusFirstStepSlotPhase y (Sc x.1.1) (Z x.1.1) x.1.2 x.2
  have henum (s : Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))) :
      firstTreePatchEnum n (idx s) = (label s).1 := by
    simp only [idx, firstTreePatchSlotIndex, Equiv.apply_symm_apply]
    rfl
  let Fb (x : Σ v, Fin (n v)) : ℂ := torusFirstStepSlotPhase y (Sc x.1) (Z x.1) x.2 true
  let Fw (x : Σ v, Fin (n v)) : ℂ := torusFirstStepSlotPhase y (Sc x.1) (Z x.1) x.2 false
  have hB (i : Fin (firstTreeRoleCount role .fastBlack)) :
      gB i = slotFn (label (firstTreeRoleBlackSlot role hbal i)) := by
    have hc := firstTreeChoiceRole_fastBlack _ P _ (firstTreeRoleBlackSlot_role role hbal i)
    have e1 : gB i = Fb (firstTreePatchEnum n (rowIx i)) := rfl
    rw [e1, henum]
    change Fb (label _).1 = torusFirstStepSlotPhase y (Sc (label _).1.1) (Z (label _).1.1)
      (label _).1.2 (label (firstTreeRoleBlackSlot role hbal i)).2
    rw [hc]
  have hW (j : Fin (firstTreeRoleCount role .fastBlack)) :
      gW j = slotFn (label (firstTreeRoleWhiteSlot role hbal j)) := by
    have hc := firstTreeChoiceRole_fastWhite _ P _ (firstTreeRoleWhiteSlot_role role hbal j)
    have e1 : gW j = Fw (firstTreePatchEnum n (colIx j)) := rfl
    rw [e1, henum]
    change Fw (label _).1 = torusFirstStepSlotPhase y (Sc (label _).1.1) (Z (label _).1.1)
      (label _).1.2 (label (firstTreeRoleWhiteSlot role hbal j)).2
    rw [hc]
  have hE (j : Fin (firstTreeRoleCount role .external)) :
      ext j = slotFn (label (firstTreeRoleExternalSlot role hbal j)) := rfl
  simp only [hB, hW, hE]
  rw [firstTreeRole_prod_slots role hbal (fun s => slotFn (label s)),
    firstTreePatchWord_prod_label n slotFn]
  apply Finset.prod_congr rfl
  intro v _
  exact torusFirstStep_slotPhase_prod_lift y (Sc v) (Z v)

end TiltedIsing.Impl.RG

/-! ## Statements

Proof structure for the unit phases of the principal images in
`lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; Theorem 5.15 [`thm:torus-first-step`]). None is a source node; no premise of a source statement is involved.

* `firstTreePatchWord_prod_label` — `∏_s f(label s) = ∏_v ∏_k f((v,k),true) f((v,k),false)`
  over the occurrences of the patch words (each slot of each input once per colour).
* `firstTreeRole_prod_slots` — the fast black, fast white and external blocks of a
  balanced role assignment partition the occurrences (`firstTreeBalancedRoleEnum`).
* `firstTreeChoiceRole_fastBlack`, `_fastWhite` — fast black occurrences have
  colour `true`, fast white ones colour `false`.
* `torusFirstStep_bbfSlotPhase_prod` — for any balanced choice of the patch words,
  with rows `idx ∘ blackSlot`, columns `idx ∘ whiteSlot`, external slots
  `label ∘ externalSlot` (exactly the BBF entry of `torusFirstStepBBFCoordinateEntry`):
  `∏ gB · ∏ gW · ∏ ext = ∏_v ∏_k slot(Sc v, 0, k, true) · slot(Sc v, 0, k, false)`,
  where `gB`, `gW` are the row and column phases of
  `torusFirstStep_projectedSummand_planarLift` and `ext` the slot part of its
  external phases. Independent of the lifts `Z`.
-/
