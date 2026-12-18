-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumChildren
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveSibling

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeChildren
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveColorSlices

/-! # Positive allocated children of the one-sided production scalar -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- An arbitrary positively allocated child uses an envelope at its own
first source. The same array bounds every original vacuum color and
placement, including when this child owns the first source and when
there is only one child. -/
theorem unmarkedVacuumPositiveChild_le_of_predecessor {D : KernelChart} {r m o : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (owner : Fin (m + 1) → Fin (r + 1))
    (i : Fin (r + 1)) (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (b C : ℝ) (hb : 0 ≤ b)
    (hC : ∀ e v w, ‖X.source j e v w‖ ≤ C) {cap : ENNReal} :
    let s := infraredScale D.shell j
    let H : Hist j := fun a => X.history a.val
    let ζ := 1 + KernelChart.z H
    let A := X.addressRemainder j
    let T := D.item5PositiveAddressTransport.remainder X j
    ζ ≠ 0 →
    Env (item5RelativeOccurrenceRow A (T o) F (fun _ _ _ => 1) 0 b s s) cap →
    ∃ B : Item5RelativeSourceSlot o → ENNReal,
      (∑' p, B p) ≤ cap + ‖ζ‖ₑ *
        (if o = 0 then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)) (u : Pt)
        (z : (a : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner a)
        (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
        let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
        let P := item5BranchChildSourceSlot d.family d.vacuumPivot owner i ho (d.length i) (z i)
        let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
        Item5VacuumRootedLabel.childRequestWeight S b s *
          (‖(Item5CenteredState.localState D).childPart H (X.source j)
            S.word .regular d.family d.mask i p.1 (.inr ())‖ₑ +
            if d.mask i S.legs then
              ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ * (A S).cutoffMass F (fun _ _ _ => 1) else 0) ≤
          if d.mask i S.legs then ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ * B P else 0 := by
  intro s H ζ A T hζ hEnv
  obtain ⟨R, hR, hRsum⟩ := item5RelativeCutoffMass_env_of_occurrences A T F (fun _ _ _ => 1) 0 b s s hEnv
  obtain ⟨L, hLs, hL, hLsum⟩ :=
    item5_relativePreparedLocal_env_of_bilinear_support (D := D) H (X.source j) o 0 b s C hC
  let B (p : Item5RelativeSourceSlot o) := R p + ‖ζ‖ₑ * L p
  refine ⟨B, ?_, ?_⟩
  · unfold B
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact add_le_add hRsum (mul_le_mul_right hLsum _)
  intro d u z x S P p
  let y := item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot u z x i)
  let N := ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ
  let a := (Item5CenteredState.localState D).childPart H (X.source j)
    S.word .regular d.family d.mask i p.1 (.inr ())
  let V (Q : Item5RemainderSlot) := (Item5CenteredState.localState D).prepared H (X.source j)
    Q.word Q.degree Q.legs Q.positions
  have hS : S = P.atAnchor y :=
    (item5PinnedBranchEquiv_symm_childSlot d.family d.vacuumPivot owner u z x i).symm.trans
      (item5PinnedBranchEquiv_symm_inheritedSourceSlot d.family d.vacuumPivot owner i ho
        (d.length i) u z x)
  have hw : S.word ≠ [] := by
    intro he
    have hlen : (P.atAnchor y).word.length = o + 1 := List.length_ofFn
    rw [← hS, he] at hlen
    exact Nat.succ_ne_zero o hlen.symm
  have ha : a = if d.mask i S.legs then V S else 0 := by
    let Q := item5PinnedBranchChildRequest d.family owner p i
    have hQ : Q = S := item5PinnedBranchEquiv_symm_childSlot d.family d.vacuumPivot owner u z x i
    let legsEq {A B : Item5RemainderSlot} (h : A = B) : HEq A.legs B.legs := h ▸ HEq.rfl
    have hlegs : Q.legs = S.legs := eq_of_heq (legsEq hQ)
    unfold a
    rw [Item5CenteredState.childPart_local_regular H (X.source j) S.word hw]
    change (if d.mask i Q.legs then (Item5CenteredState.localState D).prepared H (X.source j)
      S.word Q.degree Q.legs Q.positions else 0) = _
    have hp := congrArg (fun q : Item5RemainderSlot => (Item5CenteredState.localState D).prepared
      H (X.source j) S.word q.degree q.legs q.positions) hQ
    exact if_congr (iff_of_eq (congrArg (d.mask i) hlegs)) hp rfl
  have hweight : P.weight 0 b s s y = Item5VacuumRootedLabel.childRequestWeight S b s := by
    simpa only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] using
      Item5VacuumRootedLabel.weight_eq_childRequestWeight_mul_cover d owner i ho u z x 0 b s hb
        (div_pos D.shell.dStar.property (by positivity))
  change Item5VacuumRootedLabel.childRequestWeight S b s *
      (‖a‖ₑ + (if d.mask i S.legs then N * (A S).cutoffMass F (fun _ _ _ => 1) else 0)) ≤ _
  rw [ha, ← hweight]
  by_cases hm : d.mask i S.legs
  · simp only [hm, ite_true]
    rw [mul_add, mul_left_comm _ N, show V S = V (P.atAnchor y) from congrArg V hS]
    have hn : N * ‖ζ‖ₑ * L P = L P := by
      have hd : S.degree = P.1 + 2 := congrArg Item5RemainderSlot.degree hS
      by_cases hp : P.1 = 0
      · have hN : N = ‖ζ⁻¹‖ₑ := by simp [N, hd, hp]
        rw [hN, ← enorm_mul, inv_mul_cancel₀ hζ, enorm_one, one_mul]
      · rw [hLs P hp, mul_zero]
    calc
      _ ≤ L P + N * R P :=
        add_le_add (hL y P) (mul_le_mul_right (by rw [hS]; exact hR y P) N)
      _ = N * B P := by
        change _ = N * (R P + ‖ζ‖ₑ * L P)
        rw [mul_add, ← mul_assoc, hn, add_comm]
  · simp [hm]

/-- Sum the positive child relative requests at their original degree
and color. The label array is chosen before the parent color and also
controls unary scalar cutoffs. -/
theorem unmarkedVacuumPositiveChild_labelSlices_of_predecessor
    {D : KernelChart} {r m o : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (owner : Fin (m + 1) → Fin (r + 1))
    (i : Fin (r + 1)) (ho : (item5AllocationSlots owner i).length = o + 1)
    (F : Item5Cutoff) (b C : ℝ) (hb : 0 ≤ b)
    (hC : ∀ e v w, ‖X.source j e v w‖ ≤ C) {cap : ENNReal} :
    let s := infraredScale D.shell j
    let H : Hist j := fun a => X.history a.val
    let ζ := 1 + KernelChart.z H
    let A := X.addressRemainder j
    let T := D.item5PositiveAddressTransport.remainder X j
    ζ ≠ 0 →
    Env (item5RelativeOccurrenceRow A (T o) F (fun _ _ _ => 1) 0 b s s) cap →
    ∃ B : (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal,
      (∑' n, ∑ l, B n l) ≤ cap + ‖ζ‖ₑ *
        (if o = 0 then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)),
        let Z t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
        ∃ U : Z i → ENNReal,
          (∑' z, U z) ≤ ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ *
            (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then B (d.degree i) l else 0) ∧
          ∀ (u : Pt) (z : ∀ t, Z t) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
            let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
            let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
            Item5VacuumRootedLabel.childRequestWeight S b s *
              (‖(Item5CenteredState.localState D).childPart H (X.source j)
                S.word .regular d.family d.mask i p.1 (.inr ())‖ₑ +
                if d.mask i S.legs then
                  ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ * (A S).cutoffMass F (fun _ _ _ => 1) else 0) ≤ U (z i) := by
  intro s H ζ A T hζ hEnv
  obtain ⟨B, hB, hpoint⟩ := X.unmarkedVacuumPositiveChild_le_of_predecessor j owner i ho F b C hb hC hζ hEnv
  let slices (n : ℕ) (l : Fin (n + 2) → JetLeg) := ∑' p : Item5SourcePlacement (n + 2) o 0, B ⟨n, p, l⟩
  refine ⟨slices, (item5RelativeSourceSlot_tsum_colorSlices_eq B).trans_le hB, ?_⟩
  intro d Z
  let P := item5BranchChildSourceSlot d.family d.vacuumPivot owner i ho (d.length i)
  let N := ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ
  let U (z : Z i) := N * (if d.mask i (Prod.fst ∘ z.1.val) then B (P z) else 0)
  refine ⟨U, ?_, ?_⟩
  · rw [show (∑' z, U z) = N * ∑' z, if d.mask i (Prod.fst ∘ z.1.val) then B (P z) else 0
      from ENNReal.tsum_mul_left, Item5VacuumRootedLabel.tsum_positiveAllocation_mask_eq_colorSlice d owner i ho B]
  · intro u z x S p
    have hbound := hpoint d u z x
    have hn : ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ = N :=
      congrArg (fun n : ℕ => ‖ζ⁻¹ ^ (n / 2)‖ₑ) (d.length i)
    have hl : S.legs = Prod.fst ∘ (z i).1.val := rfl
    have hU : (if d.mask i S.legs then ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ * B (P (z i)) else 0) = U (z i) := by
      rw [hn, hl]
      unfold U
      split_ifs <;> simp
    exact hbound.trans_eq hU

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
