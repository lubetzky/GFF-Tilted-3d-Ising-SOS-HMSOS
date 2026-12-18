-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRootAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ContractObservations

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredLocalMarks

/-! # Finite readouts of the actual centered root marks -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredState

variable {D : KernelChart} {j : ℕ}

/-- The sum over actual field root marks as an ordered coefficient.
Both the carried term and the exterior average are outside this sum. -/
noncomputable def addressedContraction (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g g' : JetKernelOneStepPairingData D.p) (e : SourceWord) : Raw :=
  fun _ l x => ∑ v ∈ Item5FieldRootAddress.window (e := e) D j F x,
    Item5FieldRootAddress.coefficient V W H H' Γ Γ' g g' l x v

/-- The canonical field root family gives the signed centered contraction
on all degrees, in particular on the empty allocated word. -/
theorem addressedContraction_eq (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g g' : JetKernelOneStepPairingData D.p) (e : SourceWord) :
    V.addressedContraction W H H' Γ Γ' F g g' e = V.unalternatedChange W H H' Γ Γ' F g g' e := by
  funext n l x
  exact Item5FieldRootAddress.sum_window V W H H' Γ Γ' F g g' l x

end Item5CenteredState

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The canonical numerator marks in the normalized local increment.
The old contracted read alone multiplies the outgoing ratio difference. -/
theorem centeredBilinearIncrement_sub_eq_addressed (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) :
    let H : Hist j := fun i => X.history i.val
    let H' : Hist j := fun i => Y.history i.val
    let V := X.centeredPrefix F j
    let W := Y.centeredPrefix F j
    let probe := centeredBilinearProbe P e v w
    Y.centeredBilinearIncrement F P j e v w - X.centeredBilinearIncrement F P j e v w =
      probe (V.addressedContraction W H H' (X.source j) (Y.source j)
        (F.lattice j) (X.paired j) (Y.paired j) [e]) / (1 + Y.outgoing j) +
      probe (V.unalternated H (X.source j) (F.lattice j) (X.paired j) [e]) *
        ((1 + Y.outgoing j)⁻¹ - (1 + X.outgoing j)⁻¹) := by
  intro H H' V W probe
  rw [V.addressedContraction_eq]
  exact X.centeredBilinearIncrement_sub_eq_centeredChange Y F P j e v w

/-- The common finite source remainder uses the same addressed
contractions, with the original identity carry and fixed singleton trim. -/
theorem centeredSource_sub_eq_addressed (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j : ℕ) (e : PosWord) :
    let H : Hist j := fun i => X.history i.val
    let H' : Hist j := fun i => Y.history i.val
    let V := X.centeredPrefix F j
    let W := Y.centeredPrefix F j
    let word := e.1 :: e.2
    let changeField : Raw := fun n a x =>
      W.prepared H' (Y.source j) word n a x - V.prepared H (X.source j) word n a x +
        jetKernelOneStepAlternating
          (V.addressedContraction W H H' (X.source j) (Y.source j)
            (F.lattice j) (X.paired j) (Y.paired j) word n) a x
    sourceRGRawSub ((Y.centeredPrefix F (j + 1)).source e)
      ((X.centeredPrefix F (j + 1)).source e) =
      if e.2 = [] then D.item5FiniteSourceTrim (j + 1) (F.sourceTrim j) e.1 changeField
      else changeField := by
  intro H H' V W word changeField
  simpa only [centeredPrefix, H, H', V, W, word, changeField, Item5CenteredState.addressedContraction_eq]
    using V.next_source_sub_eq_centeredChange W H H' (X.source j) (Y.source j) F
      (X.paired j) (Y.paired j) e

/-- At the initial or any shell switch the scalar summands retain
the actual vacuum addresses. The whole window stays common. -/
theorem centeredScalar_sub_eq_addressed (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j : ℕ) (e : PosWord) :
    let H : Hist j := fun i => X.history i.val
    let H' : Hist j := fun i => Y.history i.val
    let V := X.centeredPrefix F j
    let W := Y.centeredPrefix F j
    Y.centeredScalar F j e - X.centeredScalar F j e =
      ∑ v ∈ Item5VacuumRootAddress.window D j (F.lattice j) (e.1 :: e.2),
        Item5VacuumRootAddress.coefficient V W H H' (X.source j) (Y.source j)
          (X.paired j) (Y.paired j) v :=
  (Item5VacuumRootAddress.sum_window _ _ _ _ _ _ _ _ _ e).symm

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
