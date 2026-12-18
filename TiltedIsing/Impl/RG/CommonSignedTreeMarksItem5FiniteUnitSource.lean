-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5JointFiniteChange
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5JointInputChange

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5JointFiniteChange
import Mathlib.Tactic

/-! # Finite observations with one factored local source -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Supply exactly one local unit source, with the shell-zero unit in the
endpoint and every positive-shell unit in the prescribed source schedule. -/
noncomputable def withUnitSource (B : Item5PrimitivePrefix D)
    (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) : Item5PrimitivePrefix D :=
  let unit (f : CoefficientRgEdge) (v' w' : Fin 2) : ℂ :=
    if f = e ∧ v' = v ∧ w' = w then 1 else 0
  { B with
    initial := fun f =>
      if k = 0 ∧ f.2 = [] then sourceLocal f.1 (unit f.1) else fun _ _ _ => 0
    source := fun i f => if i = k then unit f else fun _ _ => 0 }

/-- The source unit belongs to the chosen occurrence and is fixed
through every chronological switch. -/
theorem withUnitSource_replaceBefore (X Y : Item5PrimitivePrefix D)
    (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) (t : ℕ) :
    (X.replaceBefore Y t).withUnitSource k e v w =
      (X.withUnitSource k e v w).replaceBefore (Y.withUnitSource k e v w) t := by
  have hs : ((X.replaceBefore Y t).withUnitSource k e v w).source =
      ((X.withUnitSource k e v w).replaceBefore (Y.withUnitSource k e v w) t).source := by
    funext i
    simp only [withUnitSource, replaceBefore, ite_self]
  cases X
  cases Y
  simp only [withUnitSource, replaceBefore] at hs ⊢
  congr 1
  rw [hs]

/-- The finite zero-momentum bilinear read on a common placement
cutoff. The probe is relative to the retained source anchor. -/
noncomputable def jointFiniteOneSourceRead (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) : ℂ :=
  let label := ![jetBlackLabel v, jetWhiteLabel w]
  ∑ x ∈ P, item5FiniteOrderedField (F.lattice j) (B.paired j).value (B.jointFiniteInput F j)
    [e] 2 (fun i => (label i, JetMultiIndex.zero)) (fun i => x i + anchor e)

/-- The finite analogue of the prescribed one-source recursion.
The local carry subtraction precedes the outgoing division. -/
noncomputable def jointFiniteOneSourceRecursion (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j k : ℕ)
    (e : CoefficientRgEdge) (v w v' w' : Fin 2) : ℂ :=
  let U := B.withUnitSource k e v w
  (U.jointFiniteOneSourceRead F P j e v' w' -
    (if j = k ∧ v' = v ∧ w' = w then 1 else 0)) / (1 + B.outgoing j)

/-- The source readout's difference is the signed Wick change on the
literal prepared child words, before the outgoing divisor is compared. -/
theorem jointFiniteOneSourceRead_sub_eq_change (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) :
    let label := ![jetBlackLabel v, jetWhiteLabel w]
    Y.jointFiniteOneSourceRead F P j e v w - X.jointFiniteOneSourceRead F P j e v w =
      ∑ x ∈ P, item5FiniteFieldChange (F.lattice j) (X.paired j).value (Y.paired j).value
        (X.jointFiniteInput F j) (Y.jointFiniteInput F j) [e]
        2 (fun i => (label i, JetMultiIndex.zero)) (fun i => x i + anchor e) := by
  intro label
  simp only [jointFiniteOneSourceRead, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact congrFun (congrFun (congrFun (item5_finiteOrderedField_sub_eq_change
    (F.lattice j) (X.paired j).value (Y.paired j).value
    (X.jointFiniteInput F j) (Y.jointFiniteInput F j) [e]) 2)
    (fun i => (label i, JetMultiIndex.zero))) (fun i => x i + anchor e)

/-- The fixed unit carry is subtracted on both sides. Its difference
has the Wick comparison divided by the new outgoing divisor, plus the
outgoing-ratio difference times the unchanged carry-subtracted read. -/
theorem jointFiniteOneSourceRecursion_sub_eq_read_change (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j k : ℕ)
    (e : CoefficientRgEdge) (v w v' w' : Fin 2) :
    let q := (X.withUnitSource k e v w).jointFiniteOneSourceRead F P j e v' w'
    let q' := (Y.withUnitSource k e v w).jointFiniteOneSourceRead F P j e v' w'
    let d : ℂ := if j = k ∧ v' = v ∧ w' = w then 1 else 0
    let r := (1 + X.outgoing j)⁻¹
    let r' := (1 + Y.outgoing j)⁻¹
    Y.jointFiniteOneSourceRecursion F P j k e v w v' w' -
      X.jointFiniteOneSourceRecursion F P j k e v w v' w' =
        r' * (q' - q) + (r' - r) * (q - d) := by
  intro q q' d r r'
  change (q' - d) / (1 + Y.outgoing j) - (q - d) / (1 + X.outgoing j) = _
  rw [div_eq_mul_inv, div_eq_mul_inv]
  change (q' - d) * r' - (q - d) * r = _
  ring

/-- The factored observation uses the same finite chronological
telescope as the ordinary and positive-source prefixes. -/
theorem jointFiniteOneSourceRecursion_sub_eq_telescope (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j k : ℕ)
    (e : CoefficientRgEdge) (v w v' w' : Fin 2) :
    let observe (B : Item5PrimitivePrefix D) :=
      B.jointFiniteOneSourceRecursion F P j k e v w v' w'
    observe Y - observe X =
      (observe (X.replaceBefore Y 0) - observe X) +
        ∑ t ∈ Finset.range (j + 1),
          (observe (X.replaceBefore Y (t + 1)) - observe (X.replaceBefore Y t)) := by
  intro observe
  have hj := Nat.lt_succ_self j
  have hp : ((X.withUnitSource k e v w).replaceBefore (Y.withUnitSource k e v w)
        (j + 1)).paired j = (Y.withUnitSource k e v w).paired j := ite_eq_left hj
  have hr : (X.replaceBefore Y (j + 1)).outgoing j = Y.outgoing j := ite_eq_left hj
  have hobs : observe (X.replaceBefore Y (j + 1)) = observe Y := by
    simp only [observe, jointFiniteOneSourceRecursion, withUnitSource_replaceBefore, hr,
      jointFiniteOneSourceRead, hp,
      (X.withUnitSource k e v w).replaceBefore_jointFiniteInput (Y.withUnitSource k e v w) F hj]
  simpa only [hobs] using X.replaceBefore_telescope Y j observe

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
