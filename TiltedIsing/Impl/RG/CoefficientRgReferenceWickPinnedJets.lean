-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickPinnedPhase
import Mathlib.Tactic

/-! # Reindexing the complete Wick jets and pinned child positions -/

public section

namespace TiltedIsing.Impl.RG

/-- The complete jet assignments paired with the pinned child words
are exactly the joint index in the routed signed matching formula.
Every full word is taken in its original occurrence order. Casts
change only the displayed length of a vertex word
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
@[expose] noncomputable def GaussianOccurrenceFamily.routedPinnedJetsEquiv
    {r N : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (pivot : (v : Fin r) → Fin (A.words v).length) :
    ((Fin N → JetMultiIndex) ×
      ((v : Fin r) → {x : Fin (A.words v).length → ℤ × ℤ // x (pivot v) = 0})) ≃
      ((v : Fin r) → (Fin (d v + 2) → JetMultiIndex) ×
        JetAnchoredPositionTupleAt (d v + 1) (Fin.cast (hd v) (pivot v))) where
  toFun t v :=
    (fun i => t.1 (A.routedSlotsEquiv d hd ⟨v, i⟩),
      ⟨fun i => (t.2 v).val (Fin.cast (hd v).symm i), by simpa using (t.2 v).property⟩)
  invFun t :=
    (fun i => let slot := (A.routedSlotsEquiv d hd).symm i; (t slot.1).1 slot.2,
      fun v => ⟨fun i => (t v).2.val (Fin.cast (hd v) i), (t v).2.property⟩)
  left_inv t := by
    apply Prod.ext
    · funext i
      dsimp only
      rw [Sigma.eta, Equiv.apply_symm_apply]
    · funext v
      apply Subtype.ext
      funext i
      simp
  right_inv t := by
    funext v
    apply Prod.ext
    · funext i
      dsimp only
      change (let slot := (A.routedSlotsEquiv d hd).symm (A.routedSlotsEquiv d hd ⟨v, i⟩)
        (t slot.1).1 slot.2) = _
      rw [Equiv.symm_apply_apply]
    · apply Subtype.ext
      funext i
      simp

end TiltedIsing.Impl.RG
