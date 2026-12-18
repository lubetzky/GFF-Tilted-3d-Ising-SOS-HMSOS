-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellImageReindex
public import TiltedIsing.Impl.RG.CoefficientRgReferenceVertexAnchors
import Mathlib.Tactic

/-! # Absolute output lifts in the pinned child coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Internally pinned words on the original occurrence partition. -/
abbrev HmsosSampledShellChildRelative
    {r n : ℕ} (a : GaussianOccurrenceFamily (Fin r) n)
    (pivot : (i : Fin r) → Fin (a.words i).length) :=
  (i : Fin r) → {z : Fin (a.words i).length → ℤ × ℤ // z (pivot i) = 0}

/-- The positions of all occurrences split into the complete relative
word at each vertex and its absolute anchor. Both marked and ordinary
anchors are absolute at this stage. -/
@[expose] noncomputable def hmsosSampledShell_childAbsoluteEquiv
    {r n : ℕ} (a : GaussianOccurrenceFamily (Fin r) n)
    (pivot : (i : Fin r) → Fin (a.words i).length) :
    HmsosSampledShellChildRelative a pivot × (Fin r → ℤ × ℤ) ≃ (Fin n → ℤ × ℤ) where
  toFun p j := (p.1 (a.owner j)).val (a.wordSlot j) + p.2 (a.owner j)
  invFun x := (fun i => ⟨fun j => x ((a.words i).get j) - x ((a.words i).get (pivot i)),
    sub_self _⟩, fun i => x ((a.words i).get (pivot i)))
  left_inv p := by
    have hSlot (i : Fin r) (j : Fin (a.words i).length) :
        (⟨a.owner ((a.words i).get j), a.wordSlot ((a.words i).get j)⟩ :
          Σ i, Fin (a.words i).length) = ⟨i, j⟩ :=
      a.word_slots_bijective.1 (a.get_wordSlot _)
    let x (t : Σ i, Fin (a.words i).length) := (p.1 t.1).val t.2 + p.2 t.1
    have hAnchor (i : Fin r) : x ⟨a.owner ((a.words i).get (pivot i)),
        a.wordSlot ((a.words i).get (pivot i))⟩ = p.2 i := by
      rw [hSlot]
      simp only [x, (p.1 i).property, zero_add]
    apply Prod.ext
    · funext i
      apply Subtype.ext
      funext j
      change x ⟨a.owner ((a.words i).get j), a.wordSlot ((a.words i).get j)⟩ -
        x ⟨a.owner ((a.words i).get (pivot i)), a.wordSlot ((a.words i).get (pivot i))⟩ =
          (p.1 i).val j
      rw [hSlot, hAnchor]
      exact add_sub_cancel_right _ _
    · exact funext hAnchor
  right_inv x := by
    funext j
    dsimp only
    rw [a.get_wordSlot, sub_add_cancel]

/-- The anchors in the weighted position sum retain the absolute
coordinate of each marked input and one quotient point at every
ordinary input. -/
abbrev HmsosSampledShellPinnedAnchors (Γ : AddSubgroup (ℤ × ℤ)) {r : ℕ}
    (pins : Finset (Fin r)) :=
  Σ u : pins → ℤ × ℤ, {x : Fin r → Q[Γ] // ∀ v : pins, x v.val = u v}

/-- Sum every quotient occurrence fibre once. The resulting absolute
positions and marked periods are equivalent to the internally pinned
child words, the source-pinned anchor table and the tree periods rooted
at the first marked child. This includes an empty retained word. -/
@[expose] noncomputable def hmsosSampledShell_allImageOccurrencesEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {r n : ℕ} (a : GaussianOccurrenceFamily (Fin r) n)
    (pivot : (i : Fin r) → Fin (a.words i).length)
    (pins : Finset (Fin r)) (root : Fin r) (hroot : root ∈ pins) :
    HmsosSampledShellChildRelative a pivot ×
      (HmsosSampledShellPinnedAnchors Γ pins × {η : Fin r → Γ // η root = 0}) ≃
    (Σ x : Fin n → Q[Γ], {z : Fin n → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j} ×
      {δ : Fin r → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}) := by
  let proj (z : Fin n → ℤ × ℤ) (j : Fin n) : Q[Γ] := z j
  let E := hmsosSampledShell_outgoingImageAnchorsEquiv Γ pins root hroot
  let Y := {δ : Fin r → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
  let F (x : Fin n → Q[Γ]) := {z : Fin n → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j}
  let e (x : Fin n → Q[Γ]) : (proj ⁻¹' {x}) ≃ F x :=
    Equiv.subtypeEquivRight fun _ => funext_iff
  let fiber := (Equiv.sigmaFiberEquiv proj).symm.trans (Equiv.sigmaCongrRight e)
  exact ((Equiv.refl _).prodCongr E).trans ((Equiv.prodAssoc _ _ _).symm.trans
    (((hmsosSampledShell_childAbsoluteEquiv a pivot).prodCongr (Equiv.refl Y)).trans
      ((fiber.prodCongr (Equiv.refl Y)).trans (Equiv.sigmaProdDistrib F Y))))

set_option backward.isDefEq.respectTransparency false in
/-- The reindexing transports the signed row at each original
occurrence, including the lift added to its marked child. -/
theorem hmsosSampledShell_allImageOccurrencesEquiv_readout
    (Γ : AddSubgroup (ℤ × ℤ)) {r n : ℕ} (a : GaussianOccurrenceFamily (Fin r) n)
    (pivot : (i : Fin r) → Fin (a.words i).length)
    (pins : Finset (Fin r)) (root : Fin r) (hroot : root ∈ pins)
    (y : HmsosSampledShellChildRelative a pivot)
    (p : HmsosSampledShellPinnedAnchors Γ pins)
    (η : {η : Fin r → Γ // η root = 0}) :
    let z := hmsosSampledShell_allImageOccurrencesEquiv Γ a pivot pins root hroot (y, p, η)
    let base (i : Fin r) := if hi : i ∈ pins then p.1 ⟨i, hi⟩ else
      infraredTorusImageEquiv Γ (p.2.val i, 0)
    (∀ j, z.2.1.val j = (y (a.owner j)).val (a.wordSlot j) +
      base (a.owner j) + (η.val (a.owner j)).val) ∧
    (∀ i, z.2.2.val i = if i ∈ pins then η.val i else 0) := by
  intro z base
  refine ⟨fun j => ?_, fun _ => rfl⟩
  change (y (a.owner j)).val (a.wordSlot j) +
    (base (a.owner j) + (η.val (a.owner j)).val) = _
  exact (add_assoc _ _ _).symm

end TiltedIsing.Impl.Transfer

end
