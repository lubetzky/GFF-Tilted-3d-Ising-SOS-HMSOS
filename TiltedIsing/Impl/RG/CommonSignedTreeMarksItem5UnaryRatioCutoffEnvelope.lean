-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioForward

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffEnvelope
import Mathlib.Tactic

/-! # Count fresh unary ratio births on their original cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5CenteredAddress Item5RemainderSlot

variable {D : KernelChart}

/-- The exact row read by each exterior ratio column is dominated by
its counted forward price. Both sides retain the original tag weight. -/
theorem unaryRatioExterior_le_forward
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s : ℝ) :
    let P := X.replaceBefore Y j
    let Q := X.replaceBefore Y (j + 1)
    let A := P.sourceWickAddresses Q j true
    let T := D.item5PositiveAddressTransport
    let H : Hist j := fun i => P.history i.val
    let ζ := 1 + (P.history j).2
    let ζ' := 1 + (Q.history j).2
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ζ'‖ → ‖ζ‖ ≤ 97 / 96 →
    ∀ (u : Pt) (c : Item5PositiveUnaryExteriorIndex m (P.addressRemainder j)),
      (P.unaryRatioCutoffMap Q j m c).elim 0
          (item5RelativeOccurrenceRow A (T.wick P Q j true m) F w κ b s (s / 2) u) ≤
        ENNReal.ofReal (18 * ‖(Q.history j).2 - (P.history j).2‖) *
          ((c.1.1.datum.external.factorial : ENNReal)⁻¹ *
            (ENNReal.ofReal ((17 / 16 : ℝ) ^ (c.1.1.1 + 2)) *
              Item5PositiveUnaryColumnIndex.row H (P.source j) (P.paired j)
                (T.remainder P j m) F w κ b s u c.1)) := by
  intro P Q A T H ζ ζ' hx hy hX u c
  let R := P.addressRemainder j
  let I := fieldMarksIx P Q j R (Q.addressRemainder j) (P.addressRemainderChange Q j)
  let f (ki : Σ k : Item5PositiveUnaryLabel m, (R (k.predecessor.atAnchor 0)).Ix) := ki.1.column ki.2
  cases hc : Function.partialInv f c with
  | none =>
    change (Option.bind (Function.partialInv f c) _).elim 0 _ ≤ _
    rw [hc]
    exact zero_le
  | some ki =>
    have hinj : Function.Injective f := Item5PositiveUnaryLabel.column_injective
    have hcol : f ki = c := (hinj.isPartialInv ki c).mp hc
    subst c
    rcases ki with ⟨k, i⟩
    by_cases h : Nonempty (ChannelIx k.color.datum.family)
    · rw [P.unaryRatioCutoffMap_column Q j k h.some i]
      let p := ratioLabelSlot k
      have hslot : ((k.parent.atAnchor 0).exteriorProbe D k.parentPermutation).slot = p :=
        k.parent.exteriorProbe_atAnchor_zero_slot D k.parentPermutation
      let v : I p := ⟨ratioLabelAddress k h.some, P.unaryRatioChild Q j k h.some i⟩
      let v₀ := Equiv.cast (congrArg I hslot.symm) v
      let a : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix :=
        ⟨k.parent, ⟨k.parentPermutation, v₀⟩⟩
      have ha : P.unaryRatioOriginal Q j k h.some i = a := rfl
      rw [ha]
      change item5RelativeOccurrenceRow A (T.wick P Q j true m) F w κ b s (s / 2) u a ≤ _
      let W := k.parent.weight κ b s (s / 2) u
      have hrow := P.relativeWickOccurrenceRow_eq_anchorZeroProbe Q j m true k.parent
        u F w κ b s (s / 2) k.parentPermutation v₀
      have hm := P.sourceWickProbeMass_translate_eq_of_slot Q j u (q := p) hslot v F w W
      have hprice := X.unaryRatioProbe_le_forward Y j k h.some u F w κ b s hx hy hX i
      let D₀ := 18 * ‖(Q.history j).2 - (P.history j).2‖
      let K₀ := (17 / 16 : ℝ) ^ (k.color.1 + 2)
      let R := Item5PositiveUnaryColumnIndex.row H (P.source j) (P.paired j)
        (T.remainder P j m) F w κ b s u (k.column i).1
      change P.sourceWickProbeMass Q F j true (p.translateSources u)
        (translateFieldMarksFiber P Q j u p (P.translateRemainder u j)
          (Q.translateRemainder u j) (P.translateRemainderChange Q u j) v) w W ≤
        ENNReal.ofReal (D₀ * K₀) * R at hprice
      change _ ≤ ENNReal.ofReal D₀ * ((k.color.datum.external.factorial : ENNReal)⁻¹ *
        (ENNReal.ofReal K₀ * R))
      have hmul : ENNReal.ofReal (D₀ * K₀) =
          ENNReal.ofReal D₀ * ENNReal.ofReal K₀ := ENNReal.ofReal_mul (by dsimp [D₀]; positivity)
      have hf : (((k.parent.atAnchor 0).translateSources u).degree.factorial : ENNReal)⁻¹ =
          (k.color.datum.external.factorial : ENNReal)⁻¹ :=
        congrArg (fun n : ℕ => (n.factorial : ENNReal)⁻¹) k.degree_eq.symm
      have join {x y z j j' C K R : ENNReal}
          (hrow : x = j * y) (hm : y = z) (hp : z ≤ (C * K) * R) (hf : j = j') :
          x ≤ C * (j' * (K * R)) := by
        rw [hrow, hm, hf]
        exact (mul_le_mul_right hp _).trans_eq (by ac_rfl)
      have hp' := hprice.trans_eq (congrArg (· * R) hmul)
      with_reducible exact join hrow hm hp' hf
    · change (Option.bind (Function.partialInv f (f ⟨k, i⟩)) _).elim 0 _ ≤ _
      rw [Function.partialInv_left (f := f) Item5PositiveUnaryLabel.column_injective]
      simp only [Option.bind_some, dite_eq_right h, Option.elim, zero_le]

/-- Quantitative translation-uniform envelope of the selected-child
unary birth on the original cutoff. The predecessor's tag activity is
retained multiplicatively, including a zero tagged cap. -/
theorem sourceWickUnary_ratio_env_of_shellControl
    (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) :
    let P := X.replaceBefore Y j
    let Q := X.replaceBefore Y (j + 1)
    let ζ := 1 + (P.history j).2
    let ζ' := 1 + (Q.history j).2
    let s := infraredScale D.shell j
    let T := D.item5PositiveAddressTransport
    let A := P.sourceWickAddresses Q j true
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ζ'‖ → ‖ζ‖ ≤ 97 / 96 →
    (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cΓ / b) ≤ 4 / 5 →
    JetKernelTreeShellControl (P.paired j) κ s c₁ (‖ζ‖ * cΓ) →
    ∀ {cap : ENNReal},
      Env (item5RelativeOccurrenceRow (P.addressRemainder j) (T.remainder P j m) F w κ b s s) cap →
      Env (fun u (a : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix) =>
        if P.sourceWickMarkKind Q j true (a.1.atAnchor 0) a.2 = .child then
          item5RelativeOccurrenceRow A (T.wick P Q j true m) F w κ b s
            (infraredScale D.shell (j + 1)) u a
        else 0)
        (ENNReal.ofReal (18 * ‖(Q.history j).2 - (P.history j).2‖) *
          (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) *
            (4 * jetKernelOneStepSelfConstant * cΓ / (b / (17 / 16)) ^ 2)) * cap)) := by
  intro P Q ζ ζ' s T A hx hy hX hres S cap h
  let H : Hist j := fun i => P.history i.val
  let d := ENNReal.ofReal (18 * ‖(Q.history j).2 - (P.history j).2‖)
  have hζ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hx)
  have hbase := Item5PositiveUnaryColumnIndex.degreeEnvelope_of_predecessor H (P.source j) S
    hκ hb hζ (by norm_num : (0 : ℝ) < 17 / 16) hres (T.remainder P j m) F w h
  obtain ⟨B, hB, hsum⟩ := hbase
  rw [infraredScale_succ]
  let out := item5RelativeOccurrenceRow A (T.wick P Q j true m) F w κ b s (s / 2)
  let map := P.unaryRatioCutoffMap Q j m
  have hEnv : Env (fun u c => (map c).elim 0 (out u))
      (d * (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) *
        (4 * jetKernelOneStepSelfConstant * cΓ / (b / (17 / 16)) ^ 2)) * cap)) := by
    refine ⟨fun c => d * B c, ?_, ?_⟩
    · intro u c
      exact (X.unaryRatioExterior_le_forward Y j m F w κ b s hx hy hX u c).trans
        (mul_le_mul_right (hB u c) _)
    · rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right hsum _
  exact hEnv.of_partialFibres map (X.sourceWickUnary_ratio_row_le_exterior_fibre Y j m F w κ b s (s / 2))

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
