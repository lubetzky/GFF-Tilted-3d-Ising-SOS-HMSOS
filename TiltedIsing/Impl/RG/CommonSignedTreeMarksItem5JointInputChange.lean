-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5JointFinitePrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope

import Mathlib.Tactic

/-! # Inherited and fresh occurrences in the finite prepared input -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- The signed change of the prepared positive child selects the
inherited remainder, one inverse normalization factor or the
independently supplied local source coefficient. The source word
and field tuple remain exactly those allocated to the child. -/
theorem jointFiniteInput_cons_sub (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (e : CoefficientRgEdge) (es : SourceWord)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let z := (X.history j).2
    let z' := (Y.history j).2
    let R := X.jointFiniteSource F j (e, es) n a x
    let R' := Y.jointFiniteSource F j (e, es) n a x
    Y.jointFiniteInput F j (e :: es) n a x - X.jointFiniteInput F j (e :: es) n a x =
      (1 + z')⁻¹ ^ (n / 2) * (R' - R) +
      (∑ i : Fin (n / 2), item5ProductMark (fun _ => (1 + z)⁻¹)
        (fun _ => (1 + z')⁻¹) i) * R +
      (if j ≠ 0 ∧ es = [] then
        sourceLocal e (Y.source j e) n a x - sourceLocal e (X.source j e) n a x else 0) := by
  intro z z' R R'
  have hf := item5_normalize_sub (X.jointFiniteSource F j (e, es))
    (Y.jointFiniteSource F j (e, es)) z z' n a x
  change sourceRGRawNormalize (1 + z') (Y.jointFiniteSource F j (e, es)) n a x +
      (if j ≠ 0 ∧ es = [] then sourceLocal e (Y.source j e) else fun _ _ _ => 0) n a x -
    (sourceRGRawNormalize (1 + z) (X.jointFiniteSource F j (e, es)) n a x +
      (if j ≠ 0 ∧ es = [] then sourceLocal e (X.source j e) else fun _ _ _ => 0) n a x) = _
  split_ifs with h <;> linear_combination hf

/-- Empty allocated words follow the finite ordinary prefix. A
normalization mark changes one inverse ratio, the kinetic subtraction
is still in old units, and the normalized quartic enters once. -/
theorem jointFiniteInput_nil_sub (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let z := (X.history j).2
    let z' := (Y.history j).2
    let V (B : Item5PrimitivePrefix D) :=
      sourceRGRawSub (B.jointFiniteOrdinary F j).value (D.kin j (B.history j).2).value
    let Q (B : Item5PrimitivePrefix D) :=
      if j = 0 then JetKernel.zero D.p else jetLocalQuartic D.p (B.history j).1.2.2
    Y.jointFiniteInput F j [] n a x - X.jointFiniteInput F j [] n a x =
      (1 + z')⁻¹ ^ (n / 2) *
        ((Y.jointFiniteOrdinary F j).value n a x - (X.jointFiniteOrdinary F j).value n a x -
          ((D.kin j z').value n a x - (D.kin j z).value n a x)) +
      (∑ i : Fin (n / 2), item5ProductMark (fun _ => (1 + z)⁻¹)
        (fun _ => (1 + z')⁻¹) i) * V X n a x +
      ((Q Y).value n a x - (Q X).value n a x) := by
  intro z z' V Q
  have hf := item5_normalize_sub (V X) (V Y) z z' n a x
  have hh (B : Item5PrimitivePrefix D) :
      B.jointFiniteInput F j [] n a x =
        sourceRGRawNormalize (1 + (B.history j).2) (V B) n a x + (Q B).value n a x := by
    simp only [jointFiniteInput, KernelChart.sourceInput, KernelChart.input, KernelChart.z,
      Fin.val_last, JetKernel.add, JetKernel.normalize, JetKernel.smul, V, Q,
      sourceRGRawSub, sourceRGRawNormalize, neg_one_mul, sub_eq_add_neg]
  rw [hh X, hh Y]
  simp only [z, z'] at hf ⊢
  rw [show (Y.jointFiniteOrdinary F j).value n a x - (X.jointFiniteOrdinary F j).value n a x -
        ((D.kin j (Y.history j).2).value n a x - (D.kin j (X.history j).2).value n a x) =
      V Y n a x - V X n a x by simp only [V, sourceRGRawSub]; abel]
  calc
    _ = (sourceRGRawNormalize (1 + (Y.history j).2) (V Y) n a x -
          sourceRGRawNormalize (1 + (X.history j).2) (V X) n a x) +
          ((Q Y).value n a x - (Q X).value n a x) := by abel
    _ = _ := by rw [hf]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
