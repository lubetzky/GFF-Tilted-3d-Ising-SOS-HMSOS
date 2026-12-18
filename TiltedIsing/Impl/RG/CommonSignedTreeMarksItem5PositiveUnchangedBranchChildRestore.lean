-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchSpatial
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchLabelRestore

/-! # Restore the actual untouched child occurrences at a rooted anchor -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (parent)
open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart} {r m : ℕ}

/-- An equality of slots and their complete labels identifies the
untouched child families, with the same recursive requests. -/
private theorem untouchedChildren_eq_of_slots (X : Item5PrimitivePrefix D) (j : ℕ)
    {p q : Item5RemainderSlot} (h : p = q)
    (a : Item5UnmarkedFieldAddress p.degree p.word)
    (b : Item5UnmarkedFieldAddress q.degree q.word) (hb : HEq a b) :
    X.untouchedChildren j p a = X.untouchedChildren j q b := by
  subst q
  cases eq_of_heq hb
  rfl

private noncomputable def moveChildren (X : Item5PrimitivePrefix D) (j : ℕ)
    (u : Pt) (p : Item5RemainderSlot) (a : Item5UnmarkedFieldAddress p.degree p.word) :
    (X.untouchedChildren j p a).Ix ≃
      (X.untouchedChildren j (p.translateSources u) (translateFieldAddress u a)).Ix :=
  a.2.translateChildAddresses (D := D) u (fun k : Fin (j + 1) => X.history k.val)
    (X.source j) a.1.datum.mask (X.paired j).value
    (fun k => p.legs (Fin.cast a.1.external_eq k))
    (fun k => p.positions (Fin.cast a.1.external_eq k)) (X.translateRemainder u j)

private theorem trimOccurrenceMass_moveChildren (X : Item5PrimitivePrefix D) (j : ℕ)
    (u : Pt) (p : Item5RemainderSlot) (a : Item5UnmarkedFieldAddress p.degree p.word)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : (X.untouchedChildren j p a).Ix) :
    let a' : Item5UnmarkedFieldAddress p.degree (p.translateSources u).word :=
      ⟨a.1, Item5CenteredUnmarkedAddress.translateWord u a.2⟩
    let moved := a.2.translateChildAddresses (D := D) u (fun k : Fin (j + 1) => X.history k.val)
      (X.source j) a.1.datum.mask (X.paired j).value (fun k => p.legs (Fin.cast a.1.external_eq k))
      (fun k => p.positions (Fin.cast a.1.external_eq k)) (X.translateRemainder u j) v
    trimOccurrenceMass (X.untouchedChildren j (p.translateSources u) a') F w W moved =
      trimOccurrenceMass (X.untouchedChildren j (p.translateSources u) (translateFieldAddress u a))
        F w W (moveChildren X j u p a v) := rfl

/-- Restore the whole recursive tuple through the field translation
followed by the rooted label equality. -/
noncomputable def restoreChildren (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
    let p₀ := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    (p₀.children X j d).Ix ≃ (p.children X j d).Ix := by
  intro p p₀
  let s := p₀.geometry.probeSlot
  let a := p₀.fieldAddress d
  have hs := (probeSlot_translate d pivot v u).symm
  have ha := (fieldAddress_restore d pivot v u).symm
  have he := untouchedChildren_eq_of_slots X j hs (translateFieldAddress u a) (p.fieldAddress d) ha
  exact (moveChildren X j u s a).trans (Equiv.cast (congrArg Item5AddressFamily.Ix he))

private theorem trimOccurrenceMass_cast (A B : Item5AddressFamily) (h : A = B)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : A.Ix) :
    trimOccurrenceMass A F w W v =
      trimOccurrenceMass B F w W (Equiv.cast (congrArg Item5AddressFamily.Ix h) v) := by
  subst B
  rfl

/-- The original cutoff row is dominated by the complete signed child
product at the restored rooted query. This bound keeps the original
recursive cutoff, weights and exterior average. -/
theorem originalColumn_row_le_restoredChildren (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
    let p₀ := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    ∀ i : (p₀.children X j d).Ix,
      item5RelativeOccurrenceRow (X.unchangedWickAddresses j false) (X.unchangedWickTransport j m)
        F w κ b s t u (p₀.originalColumn X j d i) ≤
      (d.external.factorial : ENNReal)⁻¹ * trimOccurrenceMass (p.children X j d) F w
        ((parent d p₀.geometry).weight κ b s t u) (restoreChildren X j d pivot v u i) := by
  intro p p₀ i
  let s₀ := p₀.geometry.probeSlot
  let a := p₀.fieldAddress d
  let v₀ := moveChildren X j u s₀ a i
  have he := untouchedChildren_eq_of_slots X j (probeSlot_translate d pivot v u).symm
    (translateFieldAddress u a) (p.fieldAddress d) (fieldAddress_restore d pivot v u).symm
  let A := X.untouchedChildren j (s₀.translateSources u) (translateFieldAddress u a)
  let B := p.children X j d
  have hmass := trimOccurrenceMass_cast A B he F w ((parent d p₀.geometry).weight κ b s t u) v₀
  have hrow := @Item5UntouchedBranchLabel.originalColumn_row_le_child D r m X j d p₀ i u F w κ b s t
  have hmoved := trimOccurrenceMass_moveChildren X j u s₀ a F w ((parent d p₀.geometry).weight κ b s t u) i
  have join {a f x y z : ENNReal} (h : a ≤ f * x) (h₁ : x = y) (h₂ : y = z) : a ≤ f * z :=
    h.trans_eq (congrArg (f * ·) (h₁.trans h₂))
  unfold restoreChildren
  rw [Equiv.trans_apply]
  with_reducible exact join hrow hmoved hmass

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
