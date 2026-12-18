-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRequestTransport

/-! # The original untouched tuple in rooted request coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

variable {D : KernelChart} {r m : ℕ}

private noncomputable def probeRequestTable (X : Item5PrimitivePrefix D) (j : ℕ)
    (p : Item5RemainderSlot) (a : Item5UnmarkedFieldAddress p.degree p.word)
    (i : Fin (a.1.siblings + 1)) : Option ℕ × List Item5ChildRequest :=
  (if j ≠ 0 ∧ subword p.word a.2.1 i = [] then some j else none,
    a.2.childRequests (D := D) (fun k : Fin (j + 1) => X.history k.val) (X.source j)
      a.1.datum.mask (fun k => p.legs (Fin.cast a.1.external_eq k))
      (fun k => p.positions (Fin.cast a.1.external_eq k)) i)

private theorem probeRequestTable_eq_rooted (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (i : Fin (r + 2)) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
    probeRequestTable X j p.geometry.probeSlot (p.fieldAddress d) i =
      rootedRequestTable X j d pivot v u i := by
  intro p
  exact @requestTable_eq_rootedRequestTable D r m X j d pivot v u i

/-- Curry the original untouched child tuple in the exact rooted
request families at each child. -/
theorem children_Ix_eq_rootedRequests (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
    (p.children X j d).Ix = ((i : Fin (r + 2)) → (rootedRequestFamily X j d pivot v u i).Ix) := by
  intro p
  let A (R : Fin (r + 2) → Option ℕ × List Item5ChildRequest) :=
    (i : Fin (r + 2)) → (Item5ChildRequest.addressList (X.addressRemainder j)
      (fun _ => .single 0) (fun _ => .single 0) (R i).1 (R i).2).Ix
  exact congrArg A (funext (probeRequestTable_eq_rooted X j d pivot v u))

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
