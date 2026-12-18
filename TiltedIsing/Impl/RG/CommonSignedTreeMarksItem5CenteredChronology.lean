-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRootRead

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredLocalMarks

/-! # Chronological reassembly on the actual centered root addresses -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5Observation

variable {D : KernelChart}

/-- The signed root comparison for the local bilinear. The ratio mark
multiplies the old contracted read, after the direct carry has canceled. -/
noncomputable def addressedBilinear (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) : ℂ :=
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  let V := X.centeredPrefix F j
  let W := Y.centeredPrefix F j
  let probe := Item5PrimitivePrefix.centeredBilinearProbe P e v w
  probe (V.addressedContraction W H H' (X.source j) (Y.source j)
      (F.lattice j) (X.paired j) (Y.paired j) [e]) / (1 + Y.outgoing j) +
    probe (V.unalternated H (X.source j) (F.lattice j) (X.paired j) [e]) *
      ((1 + Y.outgoing j)⁻¹ - (1 + X.outgoing j)⁻¹)

/-- One signed root comparison written on actual Wick addresses, with
the identity carry, fixed singleton trim and outgoing normalization in
their production positions. The unit column uses the prescribed unit
insertion on both sides. -/
noncomputable def addressedDifference (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ) : Item5Observation → ℂ
  | .scalar e =>
    ∑ v ∈ Item5VacuumRootAddress.window D j (F.lattice j) (e.1 :: e.2),
      Item5VacuumRootAddress.coefficient (X.centeredPrefix F j) (Y.centeredPrefix F j)
        (j := j) (fun i => X.history i.val) (fun i => Y.history i.val)
        (X.source j) (Y.source j) (X.paired j) (Y.paired j) v
  | .remainder e n a x =>
    let H : Hist j := fun i => X.history i.val
    let H' : Hist j := fun i => Y.history i.val
    let V := X.centeredPrefix F j
    let W := Y.centeredPrefix F j
    let word := e.1 :: e.2
    let changeField : Raw := fun N l z =>
      W.prepared H' (Y.source j) word N l z - V.prepared H (X.source j) word N l z +
        jetKernelOneStepAlternating
          (V.addressedContraction W H H' (X.source j) (Y.source j)
            (F.lattice j) (X.paired j) (Y.paired j) word N) l z
    (if e.2 = [] then D.item5FiniteSourceTrim (j + 1) (F.sourceTrim j) e.1 changeField
     else changeField) n a x
  | .bilinear e v w => addressedBilinear X Y F P j e v w
  | .unit k e v w v' w' =>
    addressedBilinear (X.withUnitSource k e v w) (Y.withUnitSource k e v w) F P j e v' w'

/-- A comparison on the canonical root addresses is the signed difference
of the two corresponding finite evaluations. -/
theorem addressedDifference_eq_sub (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ) (q : Item5Observation) :
    addressedDifference X Y F P j q = finite Y F P j q - finite X F P j q := by
  cases q with
  | scalar e => exact (X.centeredScalar_sub_eq_addressed Y F j e).symm
  | remainder e n a x =>
    exact (congrFun (congrFun (congrFun (X.centeredSource_sub_eq_addressed Y F j e) n) a) x).symm
  | bilinear e v w => exact (X.centeredBilinearIncrement_sub_eq_addressed Y F P j e v w).symm
  | unit k e v w v' w' =>
    exact ((X.withUnitSource k e v w).centeredBilinearIncrement_sub_eq_addressed
      (Y.withUnitSource k e v w) F P j e v' w').symm

/-- The endpoint change and each shell switch of the chronological
telescope use the same canonical root marks and common cutoff. -/
noncomputable def addressedSwitch (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ) (q : Item5Observation) :
    Option (Fin (j + 1)) → ℂ
  | none => addressedDifference X (X.replaceBefore Y 0) F P j q
  | some t => addressedDifference (X.replaceBefore Y t.val) (X.replaceBefore Y (t.val + 1)) F P j q

/-- The actual addressed root sum reconstructs the finite chronological
difference for the scalar, remainder, generated bilinear and unit column. -/
theorem sum_addressedSwitch (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ) (q : Item5Observation) :
    (∑ t : Option (Fin (j + 1)), addressedSwitch X Y F P j q t) =
      finite Y F P j q - finite X F P j q := by
  rw [← sum_switch_finite X Y F P j q]
  apply Finset.sum_congr rfl
  intro t _
  cases t <;> simp only [addressedSwitch, switch, addressedDifference_eq_sub]

end TiltedIsing.Impl.RG.Packet3.Item5Observation
