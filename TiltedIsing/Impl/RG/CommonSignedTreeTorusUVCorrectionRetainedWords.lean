-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedRows
import Mathlib.Tactic

/-! # Rooted output words of the cutoff correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- A retained word rooted at the designated outgoing field, together
with all ordered source offsets. -/
abbrev CorrectionRetainedWord {n : ℕ} (pin : Fin n) (m : ℕ) :=
  {z : Fin n → JetLeg × Pt // (z pin).2 = 0} × (Fin m → Pt)

/-- The relative configuration of the whole contraction, pinned at
the same retained field. -/
abbrev CorrectionCompleteWord (q : ℕ) {n : ℕ} (pin : Fin n) (m : ℕ) :=
  {z : Fin (q + q + n) → JetLeg × Pt // (z (sourceRetainedBlock q n pin)).2 = 0} × (Fin m → Pt)

/-- Split the rooted complete configuration into the outgoing word
and the complete internal word. Both directions keep the original
offset of each labelled source. -/
@[expose] def correctionCompleteWordEquiv (q : ℕ) {n : ℕ} (pin : Fin n) (m : ℕ) :
    CorrectionRetainedWord pin m × (Fin (q + q) → JetLeg × Pt) ≃
      CorrectionCompleteWord q pin m where
  toFun u := (⟨Fin.append u.2 u.1.1.val, by
    change (Fin.append u.2 u.1.1.val (Fin.natAdd (q + q) pin)).2 = 0
    simpa only [Fin.append_right] using u.1.1.property⟩, u.1.2)
  invFun u := ((⟨u.1.val ∘ sourceRetainedBlock q n, u.1.property⟩, u.2),
    fun k => u.1.val (Fin.castAdd n k))
  left_inv u := by
    rcases u with ⟨⟨⟨out, hp⟩, marks⟩, inside⟩
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) ?_
    · funext k
      exact Fin.append_right inside out k
    · funext k
      exact Fin.append_left inside out k
  right_inv u := by
    refine Prod.ext (Subtype.ext ?_) rfl
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro j
      exact Fin.append_left _ _ j
    · intro j
      exact Fin.append_right _ _ j

/-- Reorder only the retained word. The new pin follows the same
occurrence, and the labelled source offsets are unchanged. -/
@[expose] def correctionRetainedWordPerm {n : ℕ} (pin : Fin n) (m : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    CorrectionRetainedWord pin m ≃ CorrectionRetainedWord (σ.symm pin) m where
  toFun z := (⟨z.1.val ∘ σ, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    z.1.property⟩, z.2)
  invFun z := (⟨z.1.val ∘ σ.symm, z.1.property⟩, z.2)
  left_inv z := Prod.ext (Subtype.ext (funext fun k => by simp)) rfl
  right_inv z := Prod.ext (Subtype.ext (funext fun k => by simp)) rfl

/-- The outgoing spatial weight on a relative word includes every
source offset. Its jet factor uses the field scale and is independent
of the order of the retained occurrences. -/
@[expose] noncomputable def correctionRetainedWordWeight
    {n m : ℕ} {pin : Fin n} (κ s : ℝ) (z : CorrectionRetainedWord pin m) : ℝ :=
  let X := Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ z.1.val) ∪
    Set.range (rgIntegerDisplacement ∘ z.2)
  s ^ jetWordOrder (Prod.fst ∘ z.1.val) *
    Real.exp (κ * Real.sqrt (s * Metric.diam X)) / (n.factorial : ℝ)

theorem correctionRetainedWordWeight_perm
    {n m : ℕ} (pin : Fin n) (κ s : ℝ) (σ : Equiv.Perm (Fin n))
    (z : CorrectionRetainedWord pin m) :
    correctionRetainedWordWeight κ s (correctionRetainedWordPerm pin m σ z) =
      correctionRetainedWordWeight κ s z := by
  unfold correctionRetainedWordWeight
  change s ^ jetWordOrder ((Prod.fst ∘ z.1.val) ∘ σ) *
    Real.exp (κ * Real.sqrt (s * Metric.diam
      (Set.range ((rgIntegerDisplacement ∘ Prod.snd ∘ z.1.val) ∘ σ) ∪
        Set.range (rgIntegerDisplacement ∘ z.2)))) / (n.factorial : ℝ) = _
  rw [jetWordOrder_comp, σ.surjective.range_comp]

end TiltedIsing.Impl.RG.Packet3

