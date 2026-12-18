-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnParent

/-! # Complete relative labels of the positive unary columns -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The relative label of an inherited unary column, independently of
the predecessor occurrence. The permutation is expressed in the color's
external degree. -/
structure Item5PositiveUnaryLabel (m : ℕ) where
  color : JetKernelOneStepCanonicalSelfIndex
  permutation : Equiv.Perm (Fin color.datum.external)
  parent : Item5RelativeSourceSlot m
  degree_eq : color.datum.external = parent.1 + 2
  centers : Fin (color.datum.pairs + color.datum.pairs) → JetLeg × Pt

namespace Item5PositiveUnaryLabel

variable {m : ℕ} {A : Item5RemainderSlot → Item5AddressFamily}

/-- Express the permutation in the parent query's degree. -/
noncomputable def parentPermutation (k : Item5PositiveUnaryLabel m) : Equiv.Perm (Fin (k.parent.1 + 2)) :=
  (finCongr k.degree_eq).permCongr k.permutation

/-- Recover the query on which the predecessor occurrence is evaluated. -/
noncomputable def predecessor (k : Item5PositiveUnaryLabel m) : Item5RelativeSourceSlot m :=
  k.parent.unaryInput k.color k.degree_eq k.parentPermutation k.centers

/-- Restore the forward column from the complete relative label and the
predecessor occurrence. -/
noncomputable def column (k : Item5PositiveUnaryLabel m)
    (i : (A (k.predecessor.atAnchor 0)).Ix) : Item5PositiveUnaryExteriorIndex m A :=
  ⟨⟨k.color, k.predecessor.2.1, k.predecessor.2.2, i⟩, k.permutation⟩

private theorem column_parent_centers (k : Item5PositiveUnaryLabel m)
    (i : (A (k.predecessor.atAnchor 0)).Ix) :
    (k.column i).parent = k.parent ∧ (k.column i).centers = k.centers := by
  have h := Item5PositiveUnaryExteriorIndex.parent_centers_of_unaryInput
    k.parent k.color k.degree_eq k.parentPermutation k.centers i
  rw [show (finCongr k.degree_eq).permCongr.symm k.parentPermutation = k.permutation from
    (finCongr k.degree_eq).permCongr.symm_apply_apply k.permutation] at h
  exact h

/-- The exterior column determines both its complete relative label and
the occurrence of its recursive predecessor. -/
theorem column_injective :
    Function.Injective (fun ki : Σ k : Item5PositiveUnaryLabel m, (A (k.predecessor.atAnchor 0)).Ix =>
      ki.1.column ki.2) := by
  rintro ⟨⟨d, σ, r, hd, z⟩, i⟩ ⟨⟨d', σ', r', hd', z'⟩, i'⟩ h
  change column ⟨d, σ, r, hd, z⟩ i = column ⟨d', σ', r', hd', z'⟩ i' at h
  have hcolor := congrArg (fun v : Item5PositiveUnaryExteriorIndex m A => v.1.1) h
  change d = d' at hcolor
  subst d'
  have hpermutation := (Sigma.mk.inj h).2
  change HEq σ σ' at hpermutation
  cases eq_of_heq hpermutation
  have hleft := column_parent_centers (A := A) ⟨d, σ, r, hd, z⟩ i
  have hright := column_parent_centers (A := A) ⟨d, σ, r', hd', z'⟩ i'
  have hparent : r = r' :=
    hleft.1.symm.trans ((congrArg Item5PositiveUnaryExteriorIndex.parent h).trans hright.1)
  let withCenters (v : Item5PositiveUnaryExteriorIndex m A) :
      Σ c : JetKernelOneStepCanonicalSelfIndex, Fin (c.datum.pairs + c.datum.pairs) → JetLeg × Pt :=
    ⟨v.1.1, v.centers⟩
  have hc := (Sigma.mk.inj (congrArg withCenters h)).2
  have hcenters : z = z' := hleft.2.symm.trans ((eq_of_heq hc).trans hright.2)
  subst r'
  subst z'
  have hi := (Sigma.mk.inj (Sigma.mk.inj h).1).2
  have hi' := (Sigma.mk.inj (eq_of_heq hi)).2
  have hi'' := (Sigma.mk.inj (eq_of_heq hi')).2
  exact Sigma.ext rfl hi''

end Item5PositiveUnaryLabel
end TiltedIsing.Impl.RG.Packet3
