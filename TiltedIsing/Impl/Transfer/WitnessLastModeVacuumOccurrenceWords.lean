-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumPinnedSum
import Mathlib.Tactic

/-! # Reindexing pinned vacuum words after colour selection -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- Flatten the fields into the occurrence order, including their vertex labels. -/
@[expose] noncomputable def witnessLastModeVacuumWordEquiv
    {L : Type*} {r N : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2) :
    ((i : Fin (r + 1)) → Fin (degree i + 2) → JetLeg × L) ≃ (Fin N → JetLeg × L) :=
  (Equiv.piCurry (fun _ _ => JetLeg × L)).symm.trans <|
    Equiv.arrowCongr ((Equiv.sigmaCongrRight (fun i => finCongr (hlen i).symm)).trans
      a.wordSlotsEquiv) (Equiv.refl _)

private theorem vacuumWordEquiv_get
    {L : Type*} {r N : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (y : (i : Fin (r + 1)) → Fin (degree i + 2) → JetLeg × L)
    (i : Fin (r + 1)) (j : Fin (degree i + 2)) :
    witnessLastModeVacuumWordEquiv a degree hlen y ((a.words i).get ((finCongr (hlen i).symm) j)) = y i j := by
  let A := (Equiv.sigmaCongrRight (fun i => finCongr (hlen i).symm)).trans a.wordSlotsEquiv
  change Sigma.uncurry y (A.symm (A ⟨i,j⟩)) = y i j
  rw [A.symm_apply_apply]
  rfl

/-- The permutation to balanced occurrence order preserves the chosen
integrated pivot. The complete vertex words and the balanced flat
word are two presentations of the same pinned quotient positions. -/
@[expose] noncomputable def witnessLastModeVacuumOccurrenceWords
    {L : Type*} {r N : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (root : Fin (r + 1)) (pin : Fin (degree root + 2)) (x : L) :
    {y : (i : Fin (r + 1)) → Fin (degree i + 2) → JetLeg × L // (y root pin).2 = x} ≃
      {z : Fin N → JetLeg × L //
        (z ((a.words root).get ((finCongr (hlen root).symm) pin))).2 = x} :=
  (witnessLastModeVacuumWordEquiv a degree hlen).subtypeEquiv (fun y => by rw [vacuumWordEquiv_get])

/-- Reading an original vertex slot after the pinned reindexing gives
the same leg label and quotient position (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessLastMode_vacuumOccurrenceWords_get
    {L : Type*} {r N : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (root : Fin (r + 1)) (pin : Fin (degree root + 2)) (x : L)
    (y : {y : (i : Fin (r + 1)) → Fin (degree i + 2) → JetLeg × L // (y root pin).2 = x})
    (i : Fin (r + 1)) (j : Fin (degree i + 2)) :
    (witnessLastModeVacuumOccurrenceWords a degree hlen root pin x y).val
      ((a.words i).get ((finCongr (hlen i).symm) j)) = y.val i j := by
  exact vacuumWordEquiv_get a degree hlen y.val i j

/-- The pinned sum of a channel with fixed Wick history uses the
same vertex rows before and after flattening. The covariance and Wick
sign stay inside the arbitrary flat-word factor `C`. -/
theorem witnessLastMode_vacuumPinnedSum_reindex
    {L : Type*} [Fintype L] {r N : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (degree : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = degree i + 2)
    (root : Fin (r + 1)) (pin : Fin (degree root + 2)) (x : L)
    (U : (i : Fin (r + 1)) → (Fin (degree i + 2) → JetLeg × L) → ℂ)
    (C : (Fin N → JetLeg × L) → ℂ) :
    let E := witnessLastModeVacuumOccurrenceWords a degree hlen root pin x
    (∑ y : {y : (i : Fin (r + 1)) → Fin (degree i + 2) → JetLeg × L // (y root pin).2 = x},
      (∏ i, U i (y.val i)) * C (E y).val) =
      ∑ z : {z : Fin N → JetLeg × L //
        (z ((a.words root).get ((finCongr (hlen root).symm) pin))).2 = x},
        (∏ i, U i (fun j => z.val ((a.words i).get ((finCongr (hlen i).symm) j)))) * C z.val := by
  intro E
  rw [← E.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  have h (i : Fin (r + 1)) :
      (fun j => (E y).val ((a.words i).get ((finCongr (hlen i).symm) j))) = y.val i :=
    funext (witnessLastMode_vacuumOccurrenceWords_get a degree hlen root pin x y i)
  simp only [h]

end TiltedIsing.Impl.Transfer
