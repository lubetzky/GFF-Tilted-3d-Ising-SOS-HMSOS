-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionBilinear

import Mathlib.Tactic

/-! # Observations of the simultaneous centered prefix

The bilinear uses the contracted part directly. The uncontracted read
is subtracted on the same probe before applying the outgoing divisor.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The single-shell connected scalar from the common centered prefix. -/
noncomputable def centeredScalar (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j : ℕ) (e : PosWord) : ℂ :=
  (B.centeredPrefix F j).scalar (j := j) (fun i => B.history i.val) (B.source j)
    (F.lattice j) (B.paired j) e

/-- Put the relative zero-momentum probe on the averaged contracted
bilinear and divide by the fixed outgoing reference divisor. -/
noncomputable def centeredBilinearIncrement (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) : ℂ :=
  let l : Fin 2 → JetLeg :=
    fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) i, JetMultiIndex.zero)
  (∑ x ∈ P, jetKernelOneStepAlternating
    ((B.centeredPrefix F j).unalternated (j := j) (fun i => B.history i.val) (B.source j)
      (F.lattice j) (B.paired j) [e] 2) l (fun i => x i + anchor e)) / (1 + B.outgoing j)

/-- The carry-subtracted probe is the value obtained by subtracting the
identity input from the full untrimmed field output on the same window. -/
theorem centeredBilinearIncrement_eq_read_sub_carry (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) :
    let V := B.centeredPrefix F j
    let H : Hist j := fun i => B.history i.val
    let read (K : Raw) := ∑ x ∈ P,
      bilinear e K ![jetBlackLabel v, jetWhiteLabel w] (fun _ => JetMultiIndex.zero) x
    B.centeredBilinearIncrement F P j e v w =
      (read (V.field H (B.source j) (F.lattice j) (B.paired j) [e]) -
        read (V.prepared H (B.source j) [e])) / (1 + B.outgoing j) := by
  intro V H read
  unfold centeredBilinearIncrement
  simp only [read, bilinear, Item5CenteredState.field, Finset.sum_add_distrib]
  congr 1
  abel

/-- Only positive source order one has a local output. -/
noncomputable def centeredPositiveBeta (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ) : SourceWord → Raw
  | [e] => sourceLocal e (B.centeredBilinearIncrement F P j e)
  | _ => fun _ _ _ => 0

/-- The source probe is unchanged when the independent covariance,
ordinary input and reference divisor have all been switched. -/
theorem replaceBefore_centeredBilinearIncrement (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) {j t : ℕ} (hj : j < t)
    (e : CoefficientRgEdge) (v w : Fin 2) :
    (X.replaceBefore Y t).centeredBilinearIncrement F P j e v w =
      Y.centeredBilinearIncrement F P j e v w := by
  have hH : (fun i : Fin (j + 1) => (X.replaceBefore Y t).history i.val) =
      fun i => Y.history i.val := by
    funext i
    exact ite_eq_left (i.isLt.trans_le hj)
  have hp : (X.replaceBefore Y t).paired j = Y.paired j := ite_eq_left hj
  have hs : (X.replaceBefore Y t).source j = Y.source j := ite_eq_left hj
  have hr : (X.replaceBefore Y t).outgoing j = Y.outgoing j := ite_eq_left hj
  simp only [centeredBilinearIncrement, X.replaceBefore_centeredPrefix Y F hj.le, hH, hp, hs, hr]

/-- The finite unit column uses exactly the same contracted probe,
with only the prescribed unit insertion in the sourced input. -/
noncomputable def centeredUnitMatrix (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j k : ℕ) (e : CoefficientRgEdge)
    (v w v' w' : Fin 2) : ℂ :=
  (B.withUnitSource k e v w).centeredBilinearIncrement F P j e v' w'

/-- The chronological reconstruction of the finite unit column on
the common centered cutoff. -/
theorem centeredUnitMatrix_sub_eq_telescope (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j k : ℕ) (e : CoefficientRgEdge)
    (v w v' w' : Fin 2) :
    Y.centeredUnitMatrix F P j k e v w v' w' - X.centeredUnitMatrix F P j k e v w v' w' =
      ((X.replaceBefore Y 0).centeredUnitMatrix F P j k e v w v' w' -
        X.centeredUnitMatrix F P j k e v w v' w') +
      ∑ t ∈ Finset.range (j + 1),
        ((X.replaceBefore Y (t + 1)).centeredUnitMatrix F P j k e v w v' w' -
          (X.replaceBefore Y t).centeredUnitMatrix F P j k e v w v' w') := by
  have hEnd :
      (X.replaceBefore Y (j + 1)).centeredUnitMatrix F P j k e v w v' w' =
        Y.centeredUnitMatrix F P j k e v w v' w' := by
    simp only [centeredUnitMatrix, withUnitSource_replaceBefore,
      replaceBefore_centeredBilinearIncrement _ _ _ _ (Nat.lt_succ_self j)]
  rw [← hEnd]
  exact X.replaceBefore_telescope Y j (fun B => B.centeredUnitMatrix F P j k e v w v' w')

/-- The finite retained unit column vanishes on an empty relative
probe, including the shell where its direct carry is injected. -/
theorem centeredUnitMatrix_empty (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j k : ℕ) (e : CoefficientRgEdge) (v w v' w' : Fin 2) :
    B.centeredUnitMatrix F ∅ j k e v w v' w' = 0 := by
  simp [centeredUnitMatrix, centeredBilinearIncrement]

/-- The finite signed source remainder is observed after its fixed trim,
on the common recursively prepared centered window. -/
theorem centeredSource_sub_eq_telescope (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j : ℕ) (e : PosWord) (n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let observe (B : Item5PrimitivePrefix D) :=
      (B.centeredPrefix F (j + 1)).source e n a x
    observe Y - observe X = observe (X.replaceBefore Y 0) - observe X +
      ∑ t ∈ Finset.range (j + 1), (observe (X.replaceBefore Y (t + 1)) -
        observe (X.replaceBefore Y t)) := by
  intro observe
  have hEnd : observe (X.replaceBefore Y (j + 1)) = observe Y :=
    congrArg (fun V : Item5CenteredState D => V.source e n a x)
      (X.replaceBefore_centeredPrefix Y F le_rfl)
  rw [← hEnd]
  exact X.replaceBefore_telescope Y j observe

/-- The connected scalar is observed at the root shell on the same
centered history and Wick placement cutoff. -/
theorem centeredScalar_sub_eq_telescope (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j : ℕ) (e : PosWord) :
    let observe (B : Item5PrimitivePrefix D) := B.centeredScalar F j e
    observe Y - observe X = observe (X.replaceBefore Y 0) - observe X +
      ∑ t ∈ Finset.range (j + 1), (observe (X.replaceBefore Y (t + 1)) -
        observe (X.replaceBefore Y t)) := by
  intro observe
  have hj := Nat.lt_succ_self j
  have hH : (fun i : Fin (j + 1) => (X.replaceBefore Y (j + 1)).history i.val) =
      fun i => Y.history i.val := by
    funext i
    exact ite_eq_left i.isLt
  have hp : (X.replaceBefore Y (j + 1)).paired j = Y.paired j := ite_eq_left hj
  have hs : (X.replaceBefore Y (j + 1)).source j = Y.source j := ite_eq_left hj
  have hEnd : observe (X.replaceBefore Y (j + 1)) = observe Y := by
    simp only [observe, centeredScalar, X.replaceBefore_centeredPrefix Y F hj.le, hH, hp, hs]
  rw [← hEnd]
  exact X.replaceBefore_telescope Y j observe

/-- The finite bilinear uses the same chronological switches as the
remainder and the connected scalar. -/
theorem centeredBilinearIncrement_sub_eq_telescope (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) :
    let observe (B : Item5PrimitivePrefix D) := B.centeredBilinearIncrement F P j e v w
    observe Y - observe X = observe (X.replaceBefore Y 0) - observe X +
      ∑ t ∈ Finset.range (j + 1), (observe (X.replaceBefore Y (t + 1)) -
        observe (X.replaceBefore Y t)) := by
  intro observe
  have hEnd : observe (X.replaceBefore Y (j + 1)) = observe Y :=
    X.replaceBefore_centeredBilinearIncrement Y F P (Nat.lt_succ_self j) e v w
  rw [← hEnd]
  exact X.replaceBefore_telescope Y j observe

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
