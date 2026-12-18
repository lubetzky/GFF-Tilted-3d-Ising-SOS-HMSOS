-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedLabelRestore

/-! # The same original Wick label under rooted and exterior restoration -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem fieldRootAddress_heq_of_child_heq {n : ℕ} {e e' : SourceWord} (he : e = e')
    (c : Item5FieldColor n) (a : Item5CenteredAddress c.datum.family e)
    (b : Item5CenteredAddress c.datum.family e') (h : HEq a b) :
    HEq (⟨c, a⟩ : Item5FieldRootAddress n e) (⟨c, b⟩ : Item5FieldRootAddress n e') := by
  subst e'
  exact heq_of_eq (Sigma.ext rfl h)

private theorem translateFieldRoot_mk {n : ℕ} {e : SourceWord} (t : Pt)
    (c : Item5FieldColor n) (b : Item5CenteredAddress c.datum.family e) :
    Item5FieldRootAddress.translateEquiv e t ⟨c, b⟩ =
      (⟨c, Item5CenteredAddress.translateWord (a := c.datum.family) (e := e) t b⟩ :
        Item5FieldRootAddress n (e.map (item5TranslateSource t))) := rfl

open Item5BranchPlacementLabel

open Item5BranchPlacementLabel

private theorem fieldAddress_heq_of_positions {r m : ℕ} {u u₀ : Pt}
    (d : JetKernelOneStepColorDatum (r + 2))
    (a : Item5BranchPlacementLabel d.family m u)
    (a₀ : Item5BranchPlacementLabel d.family m u₀) (t : Pt)
    (he : a.probeSlot.word = a₀.probeSlot.word.map (item5TranslateSource t))
    (hb : HEq
      (item5BranchAddressAt a.2.1 a.2.2.2.2 a.2.2.1 a.2.2.2.1.1 a.2.2.2.1.2)
      (Item5CenteredAddress.translateWord (a := d.family) t
        (item5BranchAddressAt a₀.2.1 a₀.2.2.2.2 a₀.2.2.1 a₀.2.2.2.1.1 a₀.2.2.2.1.2))) :
    HEq (fieldAddress d a)
      (Item5FieldRootAddress.translateEquiv (n := a₀.probeSlot.degree) a₀.probeSlot.word t
        (fieldAddress d a₀)) := by
  rcases a with ⟨π, owner, h, ⟨c, k⟩, p⟩
  rcases a₀ with ⟨π₀, owner₀, h₀, ⟨c₀, k₀⟩, p₀⟩
  let color : Item5FieldColor d.external := .inr ⟨r, ⟨d, rfl⟩⟩
  let e := List.ofFn p.2.val
  let e₀ := List.ofFn p₀.2.val
  let b : Item5CenteredAddress color.datum.family e := item5BranchAddressAt owner p h c k
  let b₀ : Item5CenteredAddress color.datum.family e₀ := item5BranchAddressAt owner₀ p₀ h₀ c₀ k₀
  unfold fieldAddress probeSlot
  dsimp only
  change HEq (⟨color, b⟩ : Item5FieldRootAddress d.external e)
    (Item5FieldRootAddress.translateEquiv (n := d.external) e₀ t ⟨color, b₀⟩)
  rw [@translateFieldRoot_mk d.external e₀ t color b₀]
  exact @fieldRootAddress_heq_of_child_heq d.external e
    (e₀.map (item5TranslateSource t)) he color b
    (Item5CenteredAddress.translateWord (a := color.datum.family) t b₀) hb

/-- The exterior colour and complete label used in the original row
are the ones recovered by translating the rooted placement. -/
theorem Item5BranchPlacementLabel.rooted_fieldAddress_restore {r m : ℕ}
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) :
    let a := (rootedEquiv (u := u) pivot).symm v
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    HEq (fieldAddress d a)
      (Item5FieldRootAddress.translateEquiv (n := a₀.probeSlot.degree) a₀.probeSlot.word u (fieldAddress d a₀)) := by
  intro a a₀
  have he := congrArg Item5RemainderSlot.word (rooted_probeSlot_translate d pivot v u)
  have hi := item5BranchAddressAt_restore (a := d.family) pivot v.2.1
    v.2.2.2.2.1 v.2.2.2.2.2 u v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2
  exact fieldAddress_heq_of_positions d a a₀ u he hi

end TiltedIsing.Impl.RG.Packet3
