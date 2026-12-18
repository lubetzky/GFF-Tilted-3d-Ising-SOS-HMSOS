-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryParentCoordinates
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryEnvelopeExterior

/-! # Recover the parent and center from a forward unary column -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PositiveUnaryExteriorIndex

open Item5RelativeSourceSlot

variable {m : ℕ} {A : Item5RemainderSlot → Item5AddressFamily}

/-- The original relative parent query of this column, with its
exterior permutation undone. -/
noncomputable def parent (v : Item5PositiveUnaryExteriorIndex m A) : Item5RelativeSourceSlot m :=
  let d := v.1.1
  let hd : d.datum.external = d.datum.external - 2 + 2 :=
    (Nat.sub_add_cancel d.datum.nonconstant).symm
  unaryOutput d hd ((finCongr hd).permCongr v.2) v.1.2.1 v.1.2.2.1

/-- The relative centers in this column retain their original order,
including their leg labels. -/
noncomputable def centers (v : Item5PositiveUnaryExteriorIndex m A) :
    Fin (v.1.1.datum.pairs + v.1.1.datum.pairs) → JetLeg × Pt :=
  item5PositiveUnaryComplete v.1.1 v.1.2.2.1 v.1.2.1.1 ∘ Fin.castAdd v.1.1.datum.external

private theorem unaryOutput_of_colorPerm_eq
    (d : JetKernelOneStepCanonicalSelfIndex) {n k : ℕ} (h : n = k)
    (hn : d.datum.external = n + 2) (hk : d.datum.external = k + 2)
    (π : Equiv.Perm (Fin d.datum.external))
    (p : Item5SourcePlacement (d.1 + 2) m 0) (l : Fin (d.1 + 2) → JetLeg) :
    unaryOutput d hn ((finCongr hn).permCongr π) p l =
      unaryOutput d hk ((finCongr hk).permCongr π) p l := by
  subst k
  rfl

/-- A forward column identifies its original parent query and center.
It carries the exterior permutation on the color's outgoing degree,
so recovering the parent does not sum or identify permutations. -/
theorem parent_centers_of_unaryInput (r : Item5RelativeSourceSlot m)
    (d : JetKernelOneStepCanonicalSelfIndex) (hd : d.datum.external = r.1 + 2)
    (π : Equiv.Perm (Fin (r.1 + 2))) (z : Fin (d.datum.pairs + d.datum.pairs) → JetLeg × Pt)
    (i : (A ((r.unaryInput d hd π z).atAnchor 0)).Ix) :
    let q := r.unaryInput d hd π z
    let v : Item5PositiveUnaryExteriorIndex m A :=
      ⟨⟨d, q.2.1, q.2.2, i⟩, (finCongr hd).permCongr.symm π⟩
    v.parent = r ∧ v.centers = z := by
  intro q v
  let hd' : d.datum.external = d.datum.external - 2 + 2 :=
    (Nat.sub_add_cancel d.datum.nonconstant).symm
  have hdeg : d.datum.external - 2 = r.1 := by
    rw [hd, Nat.add_sub_cancel]
  constructor
  · change unaryOutput d hd' ((finCongr hd').permCongr v.2) q.2.1 q.2.2 = r
    have hπ : (finCongr hd).permCongr v.2 = π := (finCongr hd).permCongr.apply_symm_apply π
    exact (unaryOutput_of_colorPerm_eq d hdeg hd' hd v.2 q.2.1 q.2.2).trans
      ((congrArg (fun p => unaryOutput d hd p q.2.1 q.2.2) hπ).trans
        (r.unaryOutput_unaryInput d hd π z))
  · change item5PositiveUnaryComplete d q.2.2 q.2.1.1 ∘ Fin.castAdd d.datum.external = z
    have he := r.unaryInput_complete d hd π z
    dsimp only at he
    rw [he]
    funext k
    let out (i : Fin d.datum.external) :=
      (r.2.2 (π (Fin.cast hd i)), r.2.1.1 (π (Fin.cast hd i)))
    change Fin.append z out (Fin.castAdd d.datum.external k) = z k
    exact Fin.append_left z out k

end TiltedIsing.Impl.RG.Packet3.Item5PositiveUnaryExteriorIndex
