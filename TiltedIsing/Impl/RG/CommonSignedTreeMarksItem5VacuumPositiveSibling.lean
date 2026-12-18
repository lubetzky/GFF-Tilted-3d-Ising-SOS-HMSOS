-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveMarkedChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumSiblingRequest
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveSibling

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedPositiveLabelSlices
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeChildren

/-! # Common majorants of positively allocated vacuum siblings -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

variable {D : KernelChart}

/-- The ordered untouched sibling reads the appropriate predecessor
and, at order one, its running bilinear. Both terms use the child's own
first-source anchor. A tag supplied by this sibling is imposed on its
predecessor, and the running bilinear is removed when the tag filter
rejects the empty list. The majorant is shared by every color datum. -/
theorem childMass_inheritedPositiveSibling_le_of_predecessor {r m o : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (owner : Fin (m + 1) → Fin (r + 1))
    (k i : Fin (r + 1)) (hik : i ≠ k) (ho : (item5AllocationSlots owner i).length = o + 1)
    (hH : Y.history j = X.history j)
    (hΓ : Y.source j = X.source j)
    (F : Item5Cutoff) (κ τ b C : ℝ) (hb : 0 ≤ b)
    (hC : ∀ e v w, ‖X.source j e v w‖ ≤ C)
    (keep : List (Option ℕ) → Prop) {cap : ENNReal} :
    let s := infraredScale D.shell j
    let H : Hist j := fun a => X.history a.val
    let ζ := 1 + KernelChart.z H
    let side := decide (i < k)
    let A := Item5ChildRequest.siblingSide (X.addressRemainder j) (Y.addressRemainder j) side
    let T := Item5BranchPlacementLabel.siblingRelativeTransport X Y j side
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    ζ ≠ 0 → Env (item5RelativeOccurrenceRow A (T o) F w κ b s s) cap →
    ∃ B : Item5RelativeSourceSlot o → ENNReal,
      (∑' p, B p) ≤ cap + ‖ζ‖ₑ *
        (if o = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
          (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0) ∧
      ∀ (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family)
        (c : Fin (r + 1) → Item5InputComponent), c i = .regular →
        ∀ (u : Pt)
          (z : (a : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner a)
          (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
          let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
          let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
          let P := item5BranchChildSourceSlot d.family d.vacuumPivot owner i ho (d.length i) (z i)
          childRequestWeight S b s * childMass X Y j d u v F κ τ i keep ≤
            if d.mask i S.legs then ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ * B P else 0 := by
  intro s H ζ side A T w hζ hEnv
  obtain ⟨R, hR, hRsum⟩ := item5RelativeCutoffMass_env_of_occurrences A T F w κ b s s hEnv
  obtain ⟨L, hLs, hL, hLsum⟩ :=
    item5_relativePreparedLocal_env_of_bilinear_support (D := D) H (X.source j) o κ b s C hC
  let Ltag (p : Item5RelativeSourceSlot o) := if keep [] then L p else 0
  let B (p : Item5RelativeSourceSlot o) := R p + ‖ζ‖ₑ * Ltag p
  refine ⟨B, ?_, ?_⟩
  · have hs : (∑' p, Ltag p) ≤ if o = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
        (3 * ENNReal.ofReal (b ^ 2 / 2 * C)) else 0 := by
      by_cases ht : keep []
      · simpa only [Ltag, ht, ite_true, and_true] using hLsum
      · simp [Ltag, ht]
    unfold B
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact add_le_add hRsum (mul_le_mul_right hs _)
  intro d h c hc u z x v S P
  let y := item5BranchChildSourceAnchor owner i ho (z i).2 (item5BranchAbsolutePivot u z x i)
  let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions)))
  let N := ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ
  let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
  let a := (Item5CenteredState.localState D).childPart H (X.source j)
    S.word (c i) d.family d.mask i p.1 (.inr ())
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
    rw [hc, Item5CenteredState.childPart_local_regular H (X.source j) S.word hw]
    change (if d.mask i Q.legs then (Item5CenteredState.localState D).prepared H (X.source j)
      S.word Q.degree Q.legs Q.positions else 0) = _
    have hp := congrArg (fun q : Item5RemainderSlot => (Item5CenteredState.localState D).prepared
      H (X.source j) S.word q.degree q.legs q.positions) hQ
    exact if_congr (iff_of_eq (congrArg (d.mask i) hlegs)) hp rfl
  have hweight : P.weight κ b s s y = childRequestWeight S b s * W :=
    weight_eq_childRequestWeight_mul_cover d owner i ho u z x κ b s hb
      (div_pos D.shell.dStar.property (by positivity))
  have hA : A = if i < k then Y.addressRemainder j else X.addressRemainder j := by
    by_cases hi : i < k <;> simp [A, side, Item5ChildRequest.siblingSide, hi]
  have hsite : (if j ≠ 0 ∧ S.word = [] then [some j] else []) = ([] : List (Option ℕ)) := by
    simp [hw]
  rw [childMass_inheritedSibling_eq_of_current X Y j d owner h c k i hik z x hH hΓ u F κ τ keep]
  change childRequestWeight S b s * (W * ((if keep (if j ≠ 0 ∧ S.word = [] then [some j] else [])
      then ‖a‖ₑ else 0) + if c i = .regular ∧ d.mask i S.legs then
      N * ((if i < k then Y.addressRemainder j else X.addressRemainder j) S).cutoffMass F w
      else 0)) ≤ _
  rw [hsite, hc, ha, ← hA]
  simp only [true_and]
  by_cases hm : d.mask i S.legs
  · simp only [hm, ite_true]
    rw [← mul_assoc, ← hweight, mul_add, mul_left_comm _ N, show V S = V (P.atAnchor y) from congrArg V hS]
    have hlocal : P.weight κ b s s y * (if keep [] then ‖V (P.atAnchor y)‖ₑ else 0) ≤ Ltag P := by
      by_cases ht : keep []
      · simpa only [Ltag, ht, ite_true] using hL y P
      · simp [Ltag, ht]
    have hn : N * ‖ζ‖ₑ * Ltag P = Ltag P := by
      have hdeg : S.degree = P.1 + 2 := congrArg Item5RemainderSlot.degree hS
      by_cases hz : P.1 = 0
      · have hN : N = ‖ζ⁻¹‖ₑ := by simp [N, hdeg, hz]
        rw [hN, ← enorm_mul, inv_mul_cancel₀ hζ, enorm_one, one_mul]
      · rw [show Ltag P = 0 by simp [Ltag, hLs P hz], mul_zero]
    calc
      _ ≤ Ltag P + N * R P :=
        add_le_add hlocal (mul_le_mul_right (by rw [hS]; exact hR y P) N)
      _ = N * B P := by
        change _ = N * (R P + ‖ζ‖ₑ * Ltag P)
        rw [mul_add, ← mul_assoc, hn, add_comm]
  · simp [hm]

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
