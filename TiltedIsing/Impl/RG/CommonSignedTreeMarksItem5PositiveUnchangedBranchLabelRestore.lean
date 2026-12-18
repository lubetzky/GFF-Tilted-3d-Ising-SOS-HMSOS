-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRequests
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedExteriorRestore

/-! # Restore an untouched field label by erasing the auxiliary mark -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

/-- Translate the ordered word and centers while retaining the original
unmarked branch color. -/
noncomputable def translateFieldAddress {n : ℕ} {e : SourceWord} (u : Pt)
    (a : Item5UnmarkedFieldAddress n e) :
    Item5UnmarkedFieldAddress n (e.map (item5TranslateSource u)) :=
  ⟨a.1, Item5CenteredUnmarkedAddress.translateWord u a.2⟩

private def eraseField {n : ℕ} {e : SourceWord} (a : Item5FieldRootAddress n e) :
    Item5UnmarkedFieldAddress n e :=
  ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1⟩

private theorem eraseField_translate {n : ℕ} {e : SourceWord} (u : Pt)
    (a : Item5FieldRootAddress n e) :
    eraseField (Item5FieldRootAddress.translateEquiv e u a) = translateFieldAddress u (eraseField a) := by
  rcases a with ⟨c, owner, h, z, comp, mark⟩
  rfl

private theorem eraseField_restore {n n' : ℕ} {e e' : SourceWord} (u : Pt)
    (hn : n = n')
    (he : e = e'.map (item5TranslateSource u))
    (a : Item5FieldRootAddress n e) (b : Item5FieldRootAddress n' e')
    (h : HEq a (Item5FieldRootAddress.translateEquiv e' u b)) :
    HEq (eraseField a) (translateFieldAddress u (eraseField b)) := by
  subst n'
  subst e
  have ha := congrArg eraseField (eq_of_heq h)
  exact heq_of_eq (ha.trans (eraseField_translate u b))

private theorem restoreGeometry {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) :
    (Item5BranchPlacementLabel.rootedEquiv (u := u) pivot).symm v.geometry =
      ((Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v).geometry := by
  rcases v with ⟨π, owner, h, c, z, x⟩
  rfl

private theorem eraseField_eq_of_geometry {r m : ℕ} {u : Pt} (d : JetKernelOneStepColorDatum (r + 2))
    (a : Item5BranchPlacementLabel d.family m u) (b : Item5UntouchedBranchLabel d.family m u)
    (h : a = b.geometry) :
    HEq (eraseField (Item5BranchPlacementLabel.fieldAddress d a)) (b.fieldAddress d) := by
  subst a
  rcases b with ⟨π, owner, h, c, z, x⟩
  rfl

private theorem eraseTranslatedField_eq_of_geometry {r m : ℕ} {u : Pt}
    (d : JetKernelOneStepColorDatum (r + 2))
    (a : Item5BranchPlacementLabel d.family m u) (b : Item5UntouchedBranchLabel d.family m u)
    (h : a = b.geometry) (s : Pt) :
    HEq (translateFieldAddress s (eraseField (Item5BranchPlacementLabel.fieldAddress d a)))
      (translateFieldAddress s (b.fieldAddress d)) := by
  subst a
  rcases b with ⟨π, owner, h, c, z, x⟩
  rfl

/-- Restoring the rooted column translates the complete untouched field
label, preserving the allocation, channel, and components. -/
theorem fieldAddress_restore {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
    let p₀ := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v
    HEq (p.fieldAddress d) (translateFieldAddress u (p₀.fieldAddress d)) := by
  intro p p₀
  let root := @geometry (r + 1) m d.pairs d.external d.family pivot v
  let a : Item5BranchPlacementLabel d.family m u :=
    (@Item5BranchPlacementLabel.rootedEquiv (r + 1) d.pairs d.external m u d.family pivot).symm root
  let a₀ : Item5BranchPlacementLabel d.family m 0 :=
    (@Item5BranchPlacementLabel.rootedEquiv (r + 1) d.pairs d.external m 0 d.family pivot).symm root
  let f := @Item5BranchPlacementLabel.fieldAddress r m u d a
  let f₀ := @Item5BranchPlacementLabel.fieldAddress r m 0 d a₀
  have h := @Item5BranchPlacementLabel.rooted_fieldAddress_restore r m d pivot root u
  have hslot := @Item5BranchPlacementLabel.rooted_probeSlot_translate r m d pivot root u
  have hn := congrArg Item5RemainderSlot.degree hslot
  have he := congrArg Item5RemainderSlot.word hslot
  have hm := @eraseField_restore a.probeSlot.degree a₀.probeSlot.degree
    a.probeSlot.word a₀.probeSlot.word u hn he f f₀ h
  have hleft := @eraseField_eq_of_geometry r m u d a p (@restoreGeometry r m d pivot v u)
  have hright := @eraseTranslatedField_eq_of_geometry r m 0 d a₀ p₀ (@restoreGeometry r m d pivot v 0) u
  with_reducible exact hleft.symm.trans (hm.trans hright)

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
