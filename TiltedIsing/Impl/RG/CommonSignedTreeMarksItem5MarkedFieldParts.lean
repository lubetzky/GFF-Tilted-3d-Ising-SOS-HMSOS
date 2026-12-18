-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressTransport

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateField

/-! # Relative addresses for the two parts of a marked field -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The actual carry and Wick families used as the two fibres of the
marked sampler input. -/
noncomputable def markedFieldPart (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (c : Bool) (p : Item5RemainderSlot) : Item5AddressFamily :=
  match c with
  | false => Item5CarryMark.addressFamily (D := D) (fun i : Fin (j + 1) => X.history i.val)
      (fun i => Y.history i.val) (X.source j) (Y.source j) p
      (X.addressRemainder j) (X.addressRemainderChange Y j)
  | true => X.addressFieldMarks Y j p (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)

/-- Translate each original field part while retaining its outer label.
The three carry labels keep their own predecessors. -/
noncomputable def translateMarkedFieldPart (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (u : Pt) (c : Bool) :
    Item5SlotTransport (X.markedFieldPart Y j c) u := by
  cases c
  · intro p
    unfold markedFieldPart Item5CarryMark.addressFamily
    refine Equiv.sigmaCongrRight fun k => ?_
    rcases k with _ | (_ | _)
    · exact X.translateRemainderChange Y u j p
    · exact X.translateRemainder u j p
    · exact Equiv.refl Unit
  · exact X.translateFieldMarks Y j u (X.translateRemainder u j)
      (Y.translateRemainder u j) (X.translateRemainderChange Y u j)

/-- Restore a fixed field part to the absolute first-source anchor. -/
noncomputable def markedFieldPartTransport (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (c : Bool) : Item5RelativeOccurrenceTransport (X.markedFieldPart Y j c) :=
  fun _ u r => (X.translateMarkedFieldPart Y j u c (r.atAnchor 0)).trans
    (Equiv.cast (congrArg (fun p => (X.markedFieldPart Y j c p).Ix)
      (r.atAnchor_eq_translate_zero u).symm))

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
