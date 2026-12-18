-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ChronologicalAddresses
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CarryMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FinitePrefix
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceTrim
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import Mathlib.Tactic

/-! # The positive-source identity carry on the simultaneous cutoff -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_finiteBilinearTrim_zeroWord [JetSamplingKernel]
    (D : InfraredShellData) (k : ℕ) (Z : Item5SamplingWindow)
    (K : (Fin 2 → JetMultiIndex) → (Fin 2 → Pt) → ℂ) (x : Fin 2 → Pt) :
    item5FiniteBilinearTrim D k Z K (fun _ => JetMultiIndex.zero) x = 0 := by
  have hrow (i : TaylorRow) : taylorOutput i ≠ (zeroWord, x) :=
    fun h => sourceTaylorOutput_ne_zeroWord i (congrArg Prod.fst h)
  change item5FiniteBilinearTrim D k Z K zeroWord x = 0
  simp only [item5FiniteBilinearTrim, carried, ite_true, hrow,
    ite_false, Finset.sum_const_zero, add_zero]

/-- The finite fixed trim removes the zero-jet bilinear at every
position, for every selected finite set of Taylor rows. -/
theorem KernelChart.item5FiniteSourceTrim_zero_bilinear (D : KernelChart)
    (k : ℕ) (Z : Item5SamplingWindow) (e : CoefficientRgEdge) (K : Raw)
    (a : Fin 2 → Fin 4) (x : Fin 2 → Pt) :
    D.item5FiniteSourceTrim k Z e K 2 (fun i => (a i, JetMultiIndex.zero)) x = 0 := by
  simp only [KernelChart.item5FiniteSourceTrim, sourceRGRawAdd, sourceRGRawSub, liftBilinear,
    sourceRGRawSector, dite_true, bilinear, sub_add_cancel, sourceBilinearAlternating,
    jetKernelOneStepAlternating, Function.comp_apply, item5_finiteBilinearTrim_zeroWord,
    mul_zero, Finset.sum_const_zero, zero_sub, add_neg_cancel]

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The singleton coefficient feeding each positive shell has passed
the finite fixed trim. Its zero-jet bilinear therefore vanishes
before the incoming ratio is applied. -/
theorem jointFiniteSource_singleton_order_zero (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j : ℕ) (e : CoefficientRgEdge) (a : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (ha : jetWordOrder a = 0) :
    B.jointFiniteSource F (j + 1) (e, []) 2 a x = 0 := by
  have hj (i : Fin 2) : (a i).2 = JetMultiIndex.zero := by
    have hb := Finset.single_le_sum (f := fun l => (a l).2.order)
      (fun l _ => Nat.zero_le (a l).2.order) (Finset.mem_univ i)
    have h := Nat.eq_zero_of_le_zero (hb.trans_eq ha)
    apply Subtype.ext
    funext l
    exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := (a i).2.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)).trans_eq h)
  have he : (fun i => ((a i).1, JetMultiIndex.zero)) = a :=
    funext fun i => Prod.ext rfl (hj i).symm
  rw [← he]
  simp only [jointFiniteSource, ite_true]
  exact D.item5FiniteSourceTrim_zero_bilinear _ _ _ _ _ _

/-- The inherited carry selected by the chronological telescope has
the full (7/8) reserve at an actual positive shell. The comparison
takes the norm of the signed inherited coefficient. This includes
the singleton marginal sector at the finite fixed trim. -/
theorem jointFiniteInput_cursor_positiveCarryMass (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) {t j : ℕ} (ht : t < j)
    (n m : ℕ) (hn : 2 ≤ n) (he : Even n) (κ b ℓ : ℝ)
    (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hℓ : 0 < ℓ) (hℓ' : ℓ ≤ 1 / 192)
    (hz : ‖(X.history j).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ))) :
    let A := X.replaceBefore Y t
    let B := X.replaceBefore Y (t + 1)
    let U : SourceWord → Raw := fun
      | [] => fun _ _ _ => 0
      | e :: es => if es.length = m then
          sourceRGRawSub (B.jointFiniteSource F j (e, es)) (A.jointFiniteSource F j (e, es))
        else fun _ _ _ => 0
    let V : SourceWord → Raw := fun
      | [] => fun _ _ _ => 0
      | e :: es => if es.length = m then
          sourceRGRawSub (B.jointFiniteInput F j (e :: es)) (A.jointFiniteInput F j (e :: es))
        else fun _ _ _ => 0
    jointSectorMass V κ b (infraredScale D.shell (j + 1)) n m ≤
      ENNReal.ofReal (memory (7 / 8) 1 0) * jointSectorMass U κ b (infraredScale D.shell j) n m := by
  intro A B U V
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hj : 0 < j := Nat.zero_le t |>.trans_lt ht
  have htrim (hn' : n = 2) (hm' : m = 0) (e : SourceWord)
      (a : Fin n → JetLeg) (x : Fin n → Pt) (ha : jetWordOrder a = 0) :
      U e n a x = 0 := by
    subst n
    subst m
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    cases e with
    | nil => rfl
    | cons f fs =>
      cases fs with
      | nil =>
        simp only [U, List.length_nil, ite_true, sourceRGRawSub,
          B.jointFiniteSource_singleton_order_zero F l f a x ha,
          A.jointFiniteSource_singleton_order_zero F l f a x ha, sub_self]
      | cons f' fs =>
        simp only [U, List.length_cons, Nat.succ_ne_zero, ite_false]
  have hV : V = fun e => sourceRGRawNormalize (1 + (X.history j).2) (U e) := by
    funext e l a x
    cases e with
    | nil => simp only [V, U, sourceRGRawNormalize, mul_zero]
    | cons f fs =>
      simp only [V, U]
      split
      · exact X.jointFiniteInput_cursor_cons_inherited Y F ht f fs l a x
      · simp only [sourceRGRawNormalize, mul_zero]
  rw [hV, infraredScale_succ]
  exact item5_normalizedCarry_jointSectorMass U n m hn he κ b _ ℓ hκ hb hs hℓ hℓ' _ hz htrim

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
