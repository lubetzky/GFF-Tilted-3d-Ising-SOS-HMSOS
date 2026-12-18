-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredTrimAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredChronology

import Mathlib.Tactic

/-! # Signed field marks with their trim and exterior addresses

The fixed trim, identity carry, and exterior average are exposed on the
same finite window as the complete centered Wick atoms.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The untrimmed source coefficient has an identity carry and one label
for each exterior permutation of a complete centered Wick mark. -/
abbrev Item5FieldMark (slot : Item5RemainderSlot) :=
  Unit ⊕ (Σ _ : Equiv.Perm (Fin slot.degree), Item5FieldRootAddress slot.degree slot.word)

namespace Item5FieldMark

variable {D : KernelChart} {j : ℕ}

/-- Apply the centered window after permuting the observed field slots. -/
noncomputable def window (D : KernelChart) (j : ℕ) (F : LatticeWindow)
    (slot : Item5RemainderSlot) : Finset (Item5FieldMark slot) :=
  (Finset.univ : Finset Unit).disjSum
    (Finset.univ.sigma fun π : Equiv.Perm (Fin slot.degree) =>
      Item5FieldRootAddress.window (e := slot.word) D j F (slot.positions ∘ π))

/-- The identity difference and the exterior-averaged Wick terms use the
same prepared states, including at shell zero. -/
noncomputable def coefficient (slot : Item5RemainderSlot)
    (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g g' : JetKernelOneStepPairingData D.p) : Item5FieldMark slot → ℂ
  | .inl _ =>
    W.prepared H' Γ' slot.word slot.degree slot.legs slot.positions -
      V.prepared H Γ slot.word slot.degree slot.legs slot.positions
  | .inr ⟨π, i⟩ =>
    ((slot.degree.factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)) *
      Item5FieldRootAddress.coefficient V W H H' Γ Γ' g g'
        (slot.legs ∘ π) (slot.positions ∘ π) i

/-- The complete field mark set reconstructs the untrimmed difference.
The exterior weight is applied to Wick marks only. -/
theorem sum_window (slot : Item5RemainderSlot)
    (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g g' : JetKernelOneStepPairingData D.p) :
    (∑ i ∈ window D j F slot, coefficient slot V W H H' Γ Γ' g g' i) =
      W.prepared H' Γ' slot.word slot.degree slot.legs slot.positions -
        V.prepared H Γ slot.word slot.degree slot.legs slot.positions +
        jetKernelOneStepAlternating (V.addressedContraction W H H' Γ Γ' F g g' slot.word slot.degree)
          slot.legs slot.positions := by
  simp only [window, Finset.sum_disjSum, Finset.sum_sigma,
    Fintype.sum_unique, coefficient, jetKernelOneStepAlternating,
    Item5CenteredState.addressedContraction, ← Finset.mul_sum, mul_assoc]

end Item5FieldMark

namespace Item5Observation

variable {D : KernelChart}

/-- A field root under its actual outer source trim probe. A probe is
kept by occurrence even when its input query duplicates another probe. -/
abbrev RemainderMark (D : KernelChart) (j : ℕ) (e : PosWord)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :=
  Σ v : Item5SourceTrimAddress, Item5FieldMark (Item5SourceTrimAddress.probe D (j + 1) e n a x v).slot

/-- Each complete signed atom retains the original trim probe and the
underlying exterior and Wick labels. -/
noncomputable def remainderMark (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j : ℕ) (e : PosWord) (n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) (i : RemainderMark D j e n a x) : ℂ :=
  let p := Item5SourceTrimAddress.probe D (j + 1) e n a x i.1
  p.weight * Item5FieldMark.coefficient (j := j) p.slot (X.centeredPrefix F j) (Y.centeredPrefix F j)
    (fun v => X.history v.val) (fun v => Y.history v.val)
    (X.source j) (Y.source j) (X.paired j) (Y.paired j) i.2

/-- The finite cutoff selects the source Taylor rows before selecting
the Wick atoms under each coefficient query. -/
noncomputable def remainderWindow (D : KernelChart) (F : Item5JointWindow)
    (j : ℕ) (e : PosWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    Finset (RemainderMark D j e n a x) :=
  (Item5SourceTrimAddress.window (F.sourceTrim j) e n).sigma fun i =>
    Item5FieldMark.window D j (F.lattice j) (Item5SourceTrimAddress.probe D (j + 1) e n a x i).slot

/-- The addressed finite remainder is the signed sum of these atoms.
The two finite histories and every projection probe remain common to
both the inherited and the fresh marks. -/
theorem sum_remainderWindow (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ) (e : PosWord)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (∑ i ∈ remainderWindow D F j e n a x, remainderMark X Y F j e n a x i) =
      addressedDifference X Y F P j (.remainder e n a x) := by
  simp only [remainderWindow, remainderMark, Finset.sum_sigma, ← Finset.mul_sum,
    Item5FieldMark.sum_window]
  exact Item5SourceTrimAddress.sum_probe D (j + 1) (F.sourceTrim j) e n a x
    (fun w k b y =>
      (Y.centeredPrefix F j).prepared (fun t => Y.history t.val) (Y.source j) w k b y -
        (X.centeredPrefix F j).prepared (fun t => X.history t.val) (X.source j) w k b y +
        jetKernelOneStepAlternating
          ((X.centeredPrefix F j).addressedContraction (Y.centeredPrefix F j)
            (fun t => X.history t.val) (fun t => Y.history t.val)
            (X.source j) (Y.source j) (F.lattice j) (X.paired j) (Y.paired j) w k) b y)

end Item5Observation

end TiltedIsing.Impl.RG.Packet3
