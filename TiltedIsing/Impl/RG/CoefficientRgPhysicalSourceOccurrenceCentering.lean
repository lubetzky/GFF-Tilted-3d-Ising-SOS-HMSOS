-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteredCumulant
public import TiltedIsing.Impl.RG.JetKernelOneStepContraction

/-! # The marked child slots in the complete Wick-ordered datum -/

public section

namespace TiltedIsing.Impl.RG

/-- The position of a marked child occurrence in a specified block of
the Wick-ordered datum, when that occurrence belongs to the block.
Injectivity makes the preimage unique. -/
@[expose] noncomputable def sourceRGOccurrenceInBlock {q N : ℕ}
    (e : Fin q ↪ Fin N) (i : Fin N) : Option (Fin q) :=
  if h : ∃ j, e j = i then some (Classical.choose h) else none

/-- Center an actual occurrence while preserving its field label and
jet. Block restriction gives the same update used in the centered
history bound (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGMoveOccurrence_comp_block {q N : ℕ}
    (e : Fin q ↪ Fin N) (z : Fin N → JetLeg × (ℤ × ℤ)) (i : Fin N) (x : ℤ × ℤ) :
    Function.update z i ((z i).1, x) ∘ e =
      sourceShellHistoryMoveSite (z ∘ e) (sourceRGOccurrenceInBlock e i) x := by
  classical
  by_cases h : ∃ j, e j = i
  · let j := Classical.choose h
    have hj : e j = i := Classical.choose_spec h
    rw [sourceRGOccurrenceInBlock, dite_eq_left h]
    change Function.update z i ((z i).1, x) ∘ e = Function.update (z ∘ e) j ((z (e j)).1, x)
    funext k
    by_cases hk : k = j
    · subst k
      rw [Function.comp_apply, hj, Function.update_self, Function.update_self]
    · have he : e k ≠ i := fun hki => hk (e.injective (hki.trans hj.symm))
      rw [Function.comp_apply, Function.update_of_ne he, Function.update_of_ne hk]
      rfl
  · rw [sourceRGOccurrenceInBlock, dite_eq_right h]
    funext k
    exact Function.update_of_ne (fun hk => h ⟨k, hk⟩) _ _

/-- The two marked legs may both be centered in the complete occurrence
datum before restricting to a block. The resulting block arrays are
exactly the two successive single-occurrence updates. -/
theorem sourceRGCenterPair_comp_block {q N : ℕ}
    (e : Fin q ↪ Fin N) (z : Fin N → JetLeg × (ℤ × ℤ))
    (i j : Fin N) (x : ℤ × ℤ) :
    let z₁ := Function.update z i ((z i).1, x)
    let z₂ := Function.update z₁ j ((z₁ j).1, x)
    z₂ ∘ e = sourceShellHistoryMoveSite
      (sourceShellHistoryMoveSite (z ∘ e) (sourceRGOccurrenceInBlock e i) x)
      (sourceRGOccurrenceInBlock e j) x := by
  intro z₁ z₂
  rw [show z₂ ∘ e = sourceShellHistoryMoveSite (z₁ ∘ e) (sourceRGOccurrenceInBlock e j) x from
    sourceRGMoveOccurrence_comp_block e z₁ j x,
    show z₁ ∘ e = _ from sourceRGMoveOccurrence_comp_block e z i x]

/-- In Wick order, moving a marked leg in the retained block leaves
the complete contracted array unchanged. This also covers an empty
contracted block. -/
theorem sourceRGMoveRetainedOccurrence_internal {q n : ℕ}
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (i : Fin n) (x : ℤ × ℤ) :
    (fun j : Fin (q + q) =>
      Function.update z (Fin.natAdd (q + q) i) ((z (Fin.natAdd (q + q) i)).1, x)
        (Fin.castAdd n j)) =
      fun j : Fin (q + q) => z (Fin.castAdd n j) := by
  funext j
  apply Function.update_of_ne
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

end TiltedIsing.Impl.RG
