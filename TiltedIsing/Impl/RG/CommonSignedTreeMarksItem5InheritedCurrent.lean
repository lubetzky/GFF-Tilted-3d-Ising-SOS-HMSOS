-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressChildren
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prefix

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredBirth

/-! # Common current data at inherited Wick occurrences -/

public section

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredState

/-- Preparing a fixed state reads the final history entry and the current
source table. Earlier history entries enter through the state itself. -/
theorem prepared_eq_of_last {D : KernelChart} {j : ℕ}
    (V : Item5CenteredState D) (H K : Hist j)
    (h : H (Fin.last j) = K (Fin.last j))
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord) :
    V.prepared H Γ e = V.prepared K Γ e := by
  cases e with
  | nil =>
    simp only [prepared, KernelChart.sourceInput, ordinaryInput, KernelChart.input,
      KernelChart.oldLocal, KernelChart.z, h]
  | cons e es =>
    simp only [prepared, KernelChart.sourceInput, KernelChart.z, h]

/-- Both regular and centered local components of a fixed state use
only the common current entry. -/
theorem component_eq_of_last {D : KernelChart} {j : ℕ}
    (V : Item5CenteredState D) (H K : Hist j)
    (h : H (Fin.last j) = K (Fin.last j))
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord) (c : Item5InputComponent) :
    V.component H Γ e c = V.component K Γ e c := by
  cases c with
  | regular =>
    simp only [component, KernelChart.z, h, V.prepared_eq_of_last H K h Γ e]
  | mass _ | oldSlope _ _ | kinetic _ _ | quartic =>
    simp only [component, KernelChart.z, h]

end Item5CenteredState

namespace Item5CenteredAddress

variable {D : KernelChart} {r q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)} {e : SourceWord}

/-- At a fixed shell, changing earlier history entries has no effect on
the primitive scalar or the slot of any recursive request. -/
theorem childRequests_eq_of_last (addr : Item5CenteredAddress a e)
    (H K : Hist j) (h : H (Fin.last j) = K (Fin.last j))
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    addr.childRequests (D := D) H K Γ Γ mask l x i =
      addr.childRequests (D := D) H H Γ Γ mask l x i := by
  simp only [childRequests, Item5CenteredState.childPart, KernelChart.z, ← h,
    (Item5CenteredState.localState D).component_eq_of_last H K h]

/-- On a shell after the birth, the two sides use the same complete
covariance fibre. The recursive families and the cutoff are preserved
when using the old current primitives on both sides. -/
theorem addressChildren_eq_of_current (addr : Item5CenteredAddress a e)
    (H K : Hist j) (h : H (Fin.last j) = K (Fin.last j))
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily) :
    addr.addressChildren (D := D) H K Γ Γ mask g g l x old new marked =
      addr.addressChildren (D := D) H H Γ Γ mask g g l x old new marked := by
  have hw :
      addr.wickFactor (D := D) H K Γ Γ mask g g l x =
        addr.wickFactor (D := D) H H Γ Γ mask g g l x := by
    simp only [wickFactor, (Item5CenteredState.localState D).component_eq_of_last H K h]
  simp only [addressChildren, hw, addr.childRequests_eq_of_last (D := D) H K h Γ mask l x]

end Item5CenteredAddress

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- At every shell strictly after an endpoint or primitive birth, both
chronological cursors use the old current history, source and pairing. -/
theorem inheritedCursors_current (X Y : Item5PrimitivePrefix D) (j : ℕ) (birth : Option ℕ)
    (hbirth : ∀ k, birth = some k → k < j) :
    let old := birth.elim X (fun k => X.replaceBefore Y k)
    let new := X.replaceBefore Y (birth.elim 0 Nat.succ)
    old.history j = new.history j ∧ old.source j = new.source j ∧
      old.paired j = new.paired j := by
  cases birth with
  | none => simp only [Option.elim, replaceBefore, Nat.not_lt_zero, ite_false, and_self]
  | some k =>
    have hk := hbirth k rfl
    simp only [Option.elim, replaceBefore, Nat.not_lt_of_ge hk.le,
      Nat.not_lt_of_ge (Nat.succ_le_of_lt hk), ite_false, and_self]

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
