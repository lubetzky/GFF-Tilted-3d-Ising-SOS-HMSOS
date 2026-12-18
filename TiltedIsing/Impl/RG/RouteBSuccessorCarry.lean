-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBTailPeriod

import TiltedIsing.Impl.RG.RouteBTestedCarryUnits
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthVanishing
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveMarkedCarry
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedCarryColumns
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimColumnSum
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimCarrySupport
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeLocalEnvelope
import TiltedIsing.Impl.RG.RouteBTestedPredecessor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RatioBirthCarry
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveAddressParity
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Telescope

/-! # Separate the actual inherited carry at a Route B successor -/

public section

open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The field addressed at a successor after excluding the inherited
normalized carry. The local birth, any divisor mark and the Wick rows
keep their original addresses and coefficients. -/
@[expose] noncomputable def packet9SuccessorOtherField {G : KernelChart}
    (X Y : Item5PrimitivePrefix G) (j : ℕ) (marked : Bool) (p : Item5RemainderSlot) :
    Item5AddressFamily := by
  classical
  cases marked
  · let U := X.addressField j p (X.addressRemainder j)
    exact { U with select := fun F => U.select F \ (X.inheritedCarryTrimInput j p).select F }
  · let U := X.addressFieldChange Y j p (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)
    exact { U with select := fun F => U.select F \ (X.markedInheritedTrimInput Y j p).select F }

private theorem splitSuccessorFieldMass {G : KernelChart} (X Y : Item5PrimitivePrefix G)
    (j : ℕ) (marked : Bool) (p : Item5RemainderSlot) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let U := if marked then X.addressFieldChange Y j p (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j)
      else X.addressField j p (X.addressRemainder j)
    let B := if marked then X.addressRemainderChange Y j else X.addressRemainder j
    let z := ((if marked then Y else X).history j).2
    U.cutoffMass F w = (item5NormalizedCarry B z p).cutoffMass F w +
      (packet9SuccessorOtherField X Y j marked p).cutoffMass F w := by
  classical
  cases marked
  · let U := X.addressField j p (X.addressRemainder j)
    let V := X.inheritedCarryTrimInput j p
    let f i := ‖U.coefficient i‖ₑ * w (U.ordinaryEndpoints i) (U.wickLinks i) (U.endpointLinks i)
    change (∑ i ∈ U.select F, f i) = _ + (∑ i ∈ U.select F \ V.select F, f i)
    have hV : (∑ i ∈ V.select F, f i) =
        (item5NormalizedCarry (X.addressRemainder j) (X.history j).2 p).cutoffMass F w := by
      change (∑ i ∈ ((X.addressRemainder j p).select F).map (X.carryEmbed j p), f i) = _
      rw [Finset.sum_map]
      rfl
    exact (Finset.sum_sdiff (X.inheritedCarryTrimInput_select_subset j p F)).symm.trans
      ((add_comm _ _).trans (congrArg (· + _) hV))
  · let U := X.addressFieldChange Y j p (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)
    let V := X.markedInheritedTrimInput Y j p
    let f i := ‖U.coefficient i‖ₑ * w (U.ordinaryEndpoints i) (U.wickLinks i) (U.endpointLinks i)
    change (∑ i ∈ U.select F, f i) = _ + (∑ i ∈ U.select F \ V.select F, f i)
    have hV : (∑ i ∈ V.select F, f i) =
        (item5NormalizedCarry (X.addressRemainderChange Y j) (Y.history j).2 p).cutoffMass F w := by
      change (∑ i ∈ ((X.addressRemainderChange Y j p).select F).map (X.markedCarryEmbed Y j p), f i) = _
      rw [Finset.sum_map]
      rfl
    exact (Finset.sum_sdiff (X.markedInheritedTrimInput_select_subset Y j p F)).symm.trans
      ((add_comm _ _).trans (congrArg (· + _) hV))

private theorem splitSuccessorRemainderMass {G : KernelChart} (X Y : Item5PrimitivePrefix G)
    (j : ℕ) (marked : Bool) (v : Item5RemainderSlot) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let R := if marked then X.addressRemainderChange Y (j + 1) else X.addressRemainder (j + 1)
    let B := if marked then X.addressRemainderChange Y j else X.addressRemainder j
    let z := ((if marked then Y else X).history j).2
    (R v).cutoffMass F w = (v.trimFamily G j (item5NormalizedCarry B z)).cutoffMass F w +
      (v.trimFamily G j (packet9SuccessorOtherField X Y j marked)).cutoffMass F w := by
  classical
  have hmarked := X.addressRemainderChange_succ_eq_trimFamily Y j v
  have hplain := X.addressRemainder_succ_eq_trimFamily j v
  cases marked
  · simp only [Bool.false_eq_true, ite_false]
    rw [hplain]
    simp only [Item5RemainderSlot.trimFamily, Item5AddressFamily.cutoffMass_bind,
      Item5AddressFamily.cutoffMass_scale, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (‖(v.canonicalProbe G j i).weight‖ₑ * ·)
        (splitSuccessorFieldMass X Y j false (v.canonicalProbe G j i).slot F w)
  · simp only [ite_true]
    rw [hmarked]
    simp only [Item5RemainderSlot.trimFamily, Item5AddressFamily.cutoffMass_bind,
      Item5AddressFamily.cutoffMass_scale, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (‖(v.canonicalProbe G j i).weight‖ₑ * ·)
        (splitSuccessorFieldMass X Y j true (v.canonicalProbe G j i).slot F w)

private theorem testedCoverMass_eq_add {G : KernelChart} {m : ℕ}
    (F : Item5Cutoff) (τ : ℝ) (A : Fin m → CoefficientRgEdge → ℂ) (κ b s : ℝ)
    (R N O : Item5RemainderSlot → Item5AddressFamily)
    (h : ∀ q (e : Fin m → CoefficientRgEdge) (l : Fin (2 * (q + 1)) → JetLeg)
      (x : Fin (2 * (q + 1)) → Pt),
      let v : Item5RemainderSlot := ⟨List.ofFn e, 2 * (q + 1), l, x⟩
      let w := Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)
      (R v).cutoffMass F w = (N v).cutoffMass F w + (O v).cutoffMass F w) :
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) R) A κ b s =
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) N) A κ b s +
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) O) A κ b s := by
  unfold packet9TestedPositiveCoverMass
  simp_rw [← ENNReal.tsum_add]
  refine tsum_congr fun q => tsum_congr fun e => tsum_congr fun l => tsum_congr fun x => ?_
  let v : Item5RemainderSlot := ⟨List.ofFn e, 2 * (q + 1), l, x⟩
  let p := (b ^ v.degree / v.degree.factorial) * (s ^ ((v.degree : ℝ) / 2) *
    (s ^ jetWordOrder l * (Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) *
      ∏ i, ‖A i (e i)‖)))
  let w := Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)
  have hrow (U : Item5RemainderSlot → Item5AddressFamily) :
      ENNReal.ofReal (‖packet9RemainderCutoffKernel G F τ (fun _ => True) U v.word v.degree l x‖ * p) =
        (U v).cutoffMass F w * ENNReal.ofReal p := by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, packet9RemainderCutoffKernel_enorm G F τ _ U v]
  simp only [mul_assoc]
  change ENNReal.ofReal (‖packet9RemainderCutoffKernel G F τ (fun _ => True) R v.word v.degree l x‖ *
    p) = ENNReal.ofReal (‖packet9RemainderCutoffKernel G F τ (fun _ => True) N v.word v.degree l x‖ *
    p) + ENNReal.ofReal (‖packet9RemainderCutoffKernel G F τ (fun _ => True) O v.word v.degree l x‖ * p)
  rw [hrow, hrow, hrow, ← add_mul, h q e l x]

/-- The tested successor mass is exactly the sum of the inherited carry
mass and the mass of the other addressed rows. Both terms use the same
cutoff and the same sampler columns as the successor. -/
theorem packet9_testedSuccessorMass_eq_carry_add_other {G : KernelChart} {m : ℕ}
    (X Y : Item5PrimitivePrefix G) (j : ℕ) (marked : Bool) (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (κ b τ : ℝ) :
    let R := if marked then X.addressRemainderChange Y (j + 1) else X.addressRemainder (j + 1)
    let B := if marked then X.addressRemainderChange Y j else X.addressRemainder j
    let z := ((if marked then Y else X).history j).2
    let s := infraredScale G.shell (j + 1)
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) R) A κ b s =
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
        (fun v => v.trimFamily G j (item5NormalizedCarry B z))) A κ b s +
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
        (fun v => v.trimFamily G j (packet9SuccessorOtherField X Y j marked))) A κ b s := by
  intro R B z s
  exact testedCoverMass_eq_add F τ A κ b s _ _ _
    (fun _ _ _ _ => splitSuccessorRemainderMass X Y j marked _ F _)

private theorem testedTrimNormalizedCarry_eq_zero {G : KernelChart} {m : ℕ}
    (F : Item5Cutoff) (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (j : ℕ)
    (U : Item5RemainderSlot → Item5AddressFamily) (κ b τ : ℝ) (z : ℂ)
    (hU : ∀ v i, (U v).coefficient i = 0) :
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
      (fun v => v.trimFamily G j (item5NormalizedCarry U z))) A κ b (infraredScale G.shell (j + 1)) = 0 := by
  let w := Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)
  let T (v : Item5RemainderSlot) := v.trimFamily G j (item5NormalizedCarry U z)
  have hmass (v : Item5RemainderSlot) : (T v).cutoffMass F w = 0 := by
    have hzero (p : Item5RemainderSlot) : (U p).cutoffMass F w = 0 := by
      unfold Item5AddressFamily.cutoffMass
      exact Finset.sum_eq_zero (fun i _ => by simp only [hU, enorm_zero, zero_mul])
    simp only [T, Item5RemainderSlot.trimFamily, Item5AddressFamily.cutoffMass_bind,
      Item5AddressFamily.cutoffMass_scale, item5NormalizedCarry, hzero, mul_zero, Finset.sum_const_zero]
  have hrow (e : SourceWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
      packet9RemainderCutoffKernel G F τ (fun _ => True) T e n l x = 0 :=
    enorm_eq_zero.mp ((packet9RemainderCutoffKernel_enorm G F τ _ T ⟨e, n, l, x⟩).trans (hmass _))
  change packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) T)
    A κ b (infraredScale G.shell (j + 1)) = 0
  simp only [packet9TestedPositiveCoverMass, hrow, norm_zero, zero_mul, ENNReal.ofReal_zero, tsum_zero]

private theorem sumOldSwitches {j : ℕ} (f : Option (Fin (j + 2)) → ENNReal)
    (h : f (some (Fin.last (j + 1))) = 0) :
    (∑ t, f t) = ∑ t : Option (Fin (j + 1)), f (t.map Fin.castSucc) := by
  simp only [Fintype.sum_option, Fin.sum_univ_castSucc (f := fun t => f (some t)),
    h, add_zero, Option.map_none, Option.map_some]

/-- The marked successor contains one additional switch at the incoming
shell. Its inherited carry vanishes because its prefix difference has
yet to act. The earlier inherited switches contract together. -/
theorem packet9_markedSuccessorMass_le_carry_add_other
    {G : KernelChart} {m : ℕ} (Y P : Item5PrescribedExpansion G)
    (hY : SourceLaw Y.toPrimitive.initial) (hP : SourceLaw P.toPrimitive.initial)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (j : ℕ)
    {κ b τ ell : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hell : 0 < ell) (hell' : ell ≤ 1 / 192) :
    let X := P.toPrimitive
    let Y' := Y.toPrimitive
    let left : Option (Fin (j + 2)) → Item5PrimitivePrefix G
      | none => X
      | some t => X.replaceBefore Y' t.val
    let right : Option (Fin (j + 2)) → Item5PrimitivePrefix G
      | none => X.replaceBefore Y' 0
      | some t => X.replaceBefore Y' (t.val + 1)
    (∀ t : Option (Fin (j + 1)),
      ‖((right (t.map Fin.castSucc)).history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ell))) →
    packet9RouteBTailIncomingMass Y P A F κ b τ (j + 2) none ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ))) * packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none +
      ∑ t, packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
        (fun v => v.trimFamily G (j + 1) (packet9SuccessorOtherField (left t) (right t) (j + 1) true)))
        A κ b (infraredScale G.shell (j + 2)) := by
  classical
  intro X Y' left right hz
  let tScale := infraredScale G.shell (j + 2)
  let cover U := packet9TestedPositiveCoverMass
    (packet9RemainderCutoffKernel G F τ (fun _ => True) U) A κ b tScale
  let carry t := cover (fun v => v.trimFamily G (j + 1)
    (item5NormalizedCarry ((left t).addressRemainderChange (right t) (j + 1)) ((right t).history (j + 1)).2))
  let rest t := cover (fun v => v.trimFamily G (j + 1)
    (packet9SuccessorOtherField (left t) (right t) (j + 1) true))
  rw [packet9RouteBTailIncomingMass_marked_eq_sum Y P A F hb.le (j + 1)]
  have hsplit :
      (∑ t, cover ((left t).addressRemainderChange (right t) (j + 2))) =
        (∑ t, carry t) + ∑ t, rest t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ =>
      packet9_testedSuccessorMass_eq_carry_add_other (left t) (right t) (j + 1) true F A κ b τ
  refine le_trans (b := (∑ t, carry t) + ∑ t, rest t) ?_ ?_
  · apply le_of_eq
    refine Eq.trans (Finset.sum_congr rfl fun t _ => ?_) hsplit
    cases t <;> rfl
  apply add_le_add_left
  let old := X.replaceBefore Y' (j + 1)
  let new := X.replaceBefore Y' (j + 2)
  have hlast : carry (some (Fin.last (j + 1))) = 0 := by
    exact testedTrimNormalizedCarry_eq_zero F A (j + 1) (old.addressRemainderChange new (j + 1))
      κ b τ (new.history (j + 1)).2
      (fun v i => X.coefficient_addressRemainderChange_eq_zero_at_birth Y' (j + 1) v i)
  rw [sumOldSwitches carry hlast]
  have contraction := packet9RouteB_chronologicalCarry_le Y P hY hP A F j (τ := τ) hκ hb hell hell'
    (fun t => by
      cases t with
      | none => exact hz none
      | some t => exact hz (some t))
  refine le_trans ?_ contraction
  apply le_of_eq
  exact Finset.sum_congr rfl fun t _ => by cases t <;> rfl

/-- The untouched terms outside the normalized carry are exactly the
prescribed preparation and the full Wick row at the queried field slot. -/
theorem packet9_successorOtherField_unmarked_mass {G : KernelChart}
    (X Y : Item5PrimitivePrefix G) (j : ℕ) (v : Item5RemainderSlot) (hv : v.word ≠ [])
    (F : Item5Cutoff) (τ : ℝ) :
    let H : Hist j := fun i => X.history i.val
    let w := Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)
    let z := (Item5CenteredState.localState G).prepared H (X.source j)
      v.word v.degree v.legs v.positions
    (packet9SuccessorOtherField X Y j false v).cutoffMass F w =
      ‖z‖ₑ + (X.addressFieldRows j v (X.addressRemainder j)).cutoffMass F w := by
  classical
  intro H w z
  let N := item5NormalizedCarry (X.addressRemainder j) (X.history j).2 v
  have hsplit := splitSuccessorFieldMass X Y j false v F w
  change (X.addressField j v (X.addressRemainder j)).cutoffMass F w =
    N.cutoffMass F w + (packet9SuccessorOtherField X Y j false v).cutoffMass F w at hsplit
  have hfinite : N.cutoffMass F w ≠ ⊤ := by
    rw [← packet9RemainderCutoffKernel_enorm G F τ (fun _ => True) (fun _ => N) v]
    exact enorm_ne_top
  apply (ENNReal.add_right_inj hfinite).mp
  rw [← hsplit, Item5PrimitivePrefix.addressField, Item5AddressFamily.cutoffMass_bind,
    Fintype.sum_bool, Item5CarryPart.addressFamily, Item5AddressFamily.cutoffMass_bind,
    Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, hv, false_and, ite_false]
  change _ + (N.cutoffMass F w + (Item5AddressFamily.single z).cutoffMass F w) = _
  have hz : (Item5AddressFamily.single z).cutoffMass F w = ‖z‖ₑ := by
    simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single, w,
      Item5AddressFamily.allSegmentsWeight]
  rw [hz]
  ac_rfl

/-- The marked terms outside the normalized carry keep the complete
divisor telescope, the local preparation change and the Wick mark. -/
theorem packet9_successorOtherField_marked_mass {G : KernelChart}
    (X Y : Item5PrimitivePrefix G) (j : ℕ) (v : Item5RemainderSlot) (F : Item5Cutoff) (τ : ℝ) :
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    let w := Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)
    let L := Item5CenteredState.localState G
    let z := L.prepared K (Y.source j) v.word v.degree v.legs v.positions -
      L.prepared H (X.source j) v.word v.degree v.legs v.positions
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    (packet9SuccessorOtherField X Y j true v).cutoffMass F w =
      ((∑ i : Fin (v.degree / 2), ‖item5ProductMark (fun _ => (1 + KernelChart.z H)⁻¹)
        (fun _ => (1 + KernelChart.z K)⁻¹) i‖ₑ) * (old v).cutoffMass F w + ‖z‖ₑ) +
      (X.addressFieldMarks Y j v old new marked).cutoffMass F w := by
  classical
  intro H K w L z old new marked
  let N := item5NormalizedCarry marked (Y.history j).2 v
  have hsplit := splitSuccessorFieldMass X Y j true v F w
  change (X.addressFieldChange Y j v old new marked).cutoffMass F w =
    N.cutoffMass F w + (packet9SuccessorOtherField X Y j true v).cutoffMass F w at hsplit
  have hfinite : N.cutoffMass F w ≠ ⊤ := by
    rw [← packet9RemainderCutoffKernel_enorm G F τ (fun _ => True) (fun _ => N) v]
    exact enorm_ne_top
  apply (ENNReal.add_right_inj hfinite).mp
  rw [← hsplit, Item5PrimitivePrefix.addressFieldChange, Item5AddressFamily.cutoffMass_bind,
    Fintype.sum_bool, Item5CarryMark.addressFamily, Item5AddressFamily.cutoffMass_bind,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  let q := fun i : Fin (v.degree / 2) => item5ProductMark
    (fun _ => (1 + KernelChart.z H)⁻¹) (fun _ => (1 + KernelChart.z K)⁻¹) i
  change _ + (N.cutoffMass F w +
    ((∑ i, ((old v).scale (q i)).cutoffMass F w) + (Item5AddressFamily.single z).cutoffMass F w)) =
    N.cutoffMass F w + (((∑ i, ‖q i‖ₑ) * (old v).cutoffMass F w + ‖z‖ₑ) +
      (X.addressFieldMarks Y j v old new marked).cutoffMass F w)
  simp only [Item5AddressFamily.cutoffMass_scale, ← Finset.sum_mul]
  have hz : (Item5AddressFamily.single z).cutoffMass F w = ‖z‖ₑ := by
    simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single, w,
      Item5AddressFamily.allSegmentsWeight]
  rw [hz]
  ac_rfl

private theorem incomingRemainder_eq_of_visited {G : KernelChart}
    (X Y : Item5PrimitivePrefix G) (j : ℕ) :
    ∀ t t' : ℕ, j ≤ t → j ≤ t' →
      (X.replaceBefore Y t).addressRemainder j = (X.replaceBefore Y t').addressRemainder j := by
  induction j with
  | zero => intros; rfl
  | succ j ih =>
    intro t t' ht ht'
    have ht₀ : j < t := ht
    have ht₁ : j < t' := ht'
    have hH : (fun i : Fin (j + 1) => (X.replaceBefore Y t).history i.val) =
        fun i => (X.replaceBefore Y t').history i.val := by
      funext i
      have hi₀ : i.val < t := i.isLt.trans_le ht
      have hi₁ : i.val < t' := i.isLt.trans_le ht'
      simp only [Item5PrimitivePrefix.replaceBefore, hi₀, hi₁, ite_true]
    have hS : (X.replaceBefore Y t).source j = (X.replaceBefore Y t').source j := by
      simp only [Item5PrimitivePrefix.replaceBefore, ht₀, ht₁, ite_true]
    have hP : (X.replaceBefore Y t).paired j = (X.replaceBefore Y t').paired j := by
      simp only [Item5PrimitivePrefix.replaceBefore, ht₀, ht₁, ite_true]
    funext v
    simp only [Item5PrimitivePrefix.addressRemainder, Item5PrimitivePrefix.addressField,
      Item5PrimitivePrefix.addressFieldRows, hH, hS, hP, ih t t' ht₀.le ht₁.le]

/-- The unmarked successor uses its own incoming normalized carry plus
the trimmed preparation and Wick rows. The cursor is clamped at each
shell, so both sides use the same visited prefix at the incoming shell. -/
theorem packet9_unmarkedSuccessorMass_le_carry_add_other
    {G : KernelChart} {m : ℕ} (Y P : Item5PrescribedExpansion G)
    (hY : SourceLaw Y.toPrimitive.initial) (hP : SourceLaw P.toPrimitive.initial)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (j p : ℕ)
    {κ b τ ell : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hell : 0 < ell) (hell' : ell ≤ 1 / 192) :
    let Z := match p with
      | 0 => P.toPrimitive
      | t + 1 => P.toPrimitive.replaceBefore Y.toPrimitive (min t (j + 2))
    ‖(Z.history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ell)) →
    packet9RouteBTailIncomingMass Y P A F κ b τ (j + 2) (some p) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ))) * packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) (some p) +
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
        (fun v => v.trimFamily G (j + 1) (packet9SuccessorOtherField Z Z (j + 1) false)))
        A κ b (infraredScale G.shell (j + 2)) := by
  intro Z hz
  have hZ : SourceLaw Z.initial := by cases p <;> assumption
  have hin : packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
      (Z.addressRemainder (j + 1))) A κ b (infraredScale G.shell (j + 1)) =
      packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) (some p) := by
    cases p with
    | zero => rfl
    | succ t =>
      have heq :
          (P.toPrimitive.replaceBefore Y.toPrimitive (min t (j + 2))).addressRemainder (j + 1) =
          (P.toPrimitive.replaceBefore Y.toPrimitive (min t (j + 1))).addressRemainder (j + 1) := by
        by_cases ht : t ≤ j + 1
        · rw [min_eq_left (by omega : t ≤ j + 2), min_eq_left ht]
        · exact incomingRemainder_eq_of_visited P.toPrimitive Y.toPrimitive (j + 1) _ _ (by omega) (by omega)
      exact congrArg (fun U => packet9TestedPositiveCoverMass
        (packet9RemainderCutoffKernel G F τ (fun _ => True) U)
        A κ b (infraredScale G.shell (j + 1))) heq
  have hs := packet9_testedSuccessorMass_eq_carry_add_other Z Z (j + 1) false F A κ b τ
  have hc := packet9_testedTrimCarryCover_le Z Z hZ hZ j F τ (fun _ => True)
    A false hκ hb hell hell' hz
  have hout : packet9RouteBTailIncomingMass Y P A F κ b τ (j + 2) (some p) =
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
        (Z.addressRemainder (j + 2))) A κ b (infraredScale G.shell (j + 2)) := by
    cases p <;> rfl
  rw [hout]
  refine hs.trans_le (add_le_add_left ?_ _)
  exact hc.trans_eq (congrArg (ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ))) * ·) hin)

/-- A past switch with unchanged current divisor and density leaves
only the marked Wick rows outside the inherited carry. This identity
is for positive-source slots and preserves every occurrence cutoff. -/
theorem packet9_successorOtherField_of_current_agreement {G : KernelChart}
    (X Y : Item5PrimitivePrefix G) (j : ℕ) (v : Item5RemainderSlot) (hv : v.word ≠ [])
    (F : Item5Cutoff) (τ : ℝ)
    (hz : (X.history j).2 = (Y.history j).2) (hsrc : X.source j = Y.source j) :
    let w := Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)
    (packet9SuccessorOtherField X Y j true v).cutoffMass F w =
      (X.addressFieldMarks Y j v (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j)).cutoffMass F w := by
  intro w
  let H : Hist j := fun i => X.history i.val
  let K : Hist j := fun i => Y.history i.val
  have hz' : KernelChart.z H = KernelChart.z K := hz
  have hlocal : (Item5CenteredState.localState G).prepared K (Y.source j)
      v.word v.degree v.legs v.positions =
      (Item5CenteredState.localState G).prepared H (X.source j) v.word v.degree v.legs v.positions := by
    unfold Item5CenteredState.prepared
    cases hw : v.word with
    | nil => exact (hv hw).elim
    | cons e es => simp only [KernelChart.sourceInput, hz', hsrc]
  have hsplit := packet9_successorOtherField_marked_mass X Y j v F τ
  change _ = (((∑ i : Fin (v.degree / 2), ‖item5ProductMark
    (fun _ => (1 + KernelChart.z H)⁻¹) (fun _ => (1 + KernelChart.z K)⁻¹) i‖ₑ) *
    (X.addressRemainder j v).cutoffMass F w +
    ‖(Item5CenteredState.localState G).prepared K (Y.source j) v.word v.degree v.legs v.positions -
      (Item5CenteredState.localState G).prepared H (X.source j) v.word v.degree v.legs v.positions‖ₑ) + _) at hsplit
  simpa only [hz', item5ProductMark, sub_self, mul_zero, enorm_zero, Finset.sum_const_zero,
    zero_mul, zero_add, hlocal] using hsplit

/-- At a split of the incoming word, apply the subword induction bounds
to the actual ordered allocation. The product pays the nonroot pins
and preserves one restart gain when the selected child is marked. -/
theorem packet9_testedMergerMass_le_of_strictSubwords
    {G : KernelChart} {m q r : ℕ} (Y P : Item5PrescribedExpansion G)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (slots : Fin (q + 1) ↪o Fin (m + 1))
    (F : Item5Cutoff) (J l : ℕ) (owner : Fin (q + 1) → Fin (r + 1))
    (mark : Option (Fin (r + 1))) (hmark : ∀ i, mark = some i → i ∈ Set.range owner)
    (side : Fin (r + 1) → ℕ) {b θ : ℝ} (κ τ cap : ℕ → ℝ)
    (hθ : 2 * θ ≤ 1 / 4) (hcap : ∀ q, 0 ≤ cap q)
    (ih : ∀ p < q, ∀ (sub : Fin (p + 1) ↪o Fin (q + 1)) t,
      packet9RouteBTailIncomingMass Y P (A ∘ slots ∘ sub) F (κ p) b (τ p) (J + l) t ≤
        ENNReal.ofReal (packet9RouteBSubwordWeight G.shell θ J p t * cap p * decay (1 / 4) ^ l)) :
    let active := Finset.univ.filter (fun i : Fin (r + 1) => i ∈ Set.range owner)
    let p := (Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ owner 0} =>
      i.val ∈ Set.range owner)).card
    let n i := (item5AllocationSlots owner i).length
    let cursor i := if mark = some i then none else some (side i)
    let mass i := if h : 0 < n i then
      packet9RouteBTailIncomingMass Y P (fun t : Fin ((n i - 1) + 1) =>
        A (slots ((item5AllocationSlotsEquiv owner i (t.cast (Nat.sub_add_cancel (Nat.succ_le_of_lt h)))).val)))
        F (κ (n i - 1)) b (τ (n i - 1)) (J + l) (cursor i)
      else 1
    2 ≤ active.card →
    ENNReal.ofReal (infraredScale G.shell (J + l) ^ (-(2 * θ * (p : ℝ)))) *
      (∏ i ∈ active, mass i) ≤
      ENNReal.ofReal (packet9RouteBSubwordWeight G.shell θ J q
        (if mark.isSome then none else some 0) * decay (1 / 4) ^ l * ∏ i ∈ active, cap (n i - 1)) := by
  classical
  intro active p n cursor mass hsplit
  let gain i := packet9RouteBSubwordWeight G.shell θ J (n i - 1) (cursor i) * decay (1 / 4) ^ l
  let f := infraredScale G.shell (J + l) ^ (-(2 * θ * (p : ℝ)))
  have hf : 0 ≤ f := Real.rpow_nonneg (div_pos G.shell.dStar.property (by positivity)).le _
  have hg i : 0 ≤ gain i := by
    unfold gain packet9RouteBSubwordWeight
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_pos G.shell.dStar.property (by positivity)).le _)
      (by split <;> positivity)) (pow_nonneg (decay_pos _).le _)
  have hchild i (hi : i ∈ active) : mass i ≤ ENNReal.ofReal (gain i * cap (n i - 1)) := by
    have hpos (i : Fin (r + 1)) (hi : i ∈ active) : 0 < n i := by
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
      exact List.length_pos_of_mem (item5AllocationSlots_mem owner i ⟨a, ha⟩)
    have hle : n i ≤ q + 1 := (Finset.single_le_sum (f := n)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq
      (Item5BranchPlacementLabel.allocationLength_sum (q + 1) (r + 1) owner)
    have hlt : n i < q + 1 := lt_of_le_of_ne hle fun heq => by
      have hs : active ⊆ {i} := by
        intro a ha
        rw [Finset.mem_singleton]
        by_contra hne
        exact (hpos a ha).ne' (Item5BranchPlacementLabel.allocationLength_eq_zero_of_full owner heq hne)
      have hcard := Finset.card_le_card hs
      rw [Finset.card_singleton] at hcard
      omega
    have hpi := hpos i hi
    let sub : Fin ((n i - 1) + 1) ↪o Fin (q + 1) :=
      (Fin.castOrderIso (by omega : (n i - 1) + 1 = n i)).toOrderEmbedding.trans
        (OrderEmbedding.ofStrictMono _ (packet9_item5AllocationSlots_strictMono owner i))
    rw [show mass i = packet9RouteBTailIncomingMass Y P (A ∘ slots ∘ sub)
        F (κ (n i - 1)) b (τ (n i - 1)) (J + l) (cursor i) by
      unfold mass
      rw [dite_eq_left hpi]
      rfl]
    simpa only [gain, mul_right_comm] using ih (n i - 1) (by omega) sub (cursor i)
  have hgain : f * (∏ i ∈ active, gain i) ≤
      packet9RouteBSubwordWeight G.shell θ J q (if mark.isSome then none else some 0) * decay (1 / 4) ^ l := by
    simpa only [gain, cursor, packet9RouteBSubwordWeight, apply_ite, Option.isNone_some, Bool.false_eq_true, ite_false] using
      packet9_merger_testedSubwordWeights_le G.shell J l owner mark hmark hθ
  calc
    _ ≤ ENNReal.ofReal f * ∏ i ∈ active, ENNReal.ofReal (gain i * cap (n i - 1)) :=
      mul_le_mul_right (Finset.prod_le_prod hchild) _
    _ = ENNReal.ofReal ((f * ∏ i ∈ active, gain i) * ∏ i ∈ active, cap (n i - 1)) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (hg i) (hcap _)),
        Finset.prod_mul_distrib, ← ENNReal.ofReal_mul hf, mul_assoc]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hgain (Finset.prod_nonneg (fun i _ => hcap _)))

/-- Bound the absolute rows of the divisor telescope in the tested cover.
The factor for the number of marked inverse factors is paid by halving the
field units. The cutoff and segment weight stay on each predecessor row. -/
theorem packet9_testedRatioRows_le {G : KernelChart} {m : ℕ}
    (B : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) (τ : ℝ)
    (A : Fin m → CoefficientRgEdge → ℂ)
    {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s)
    {ζ ζ' : ℂ} (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0)
    (hi : ‖ζ⁻¹‖ ≤ 4 / 3) (hi' : ‖ζ'⁻¹‖ ≤ 4 / 3) :
    let R (v : Item5RemainderSlot) := Item5AddressFamily.bind
      (fun _ => Finset.univ : Item5Cutoff → Finset (Fin (v.degree / 2))) fun i =>
        (B v).scale (item5ProductMark (fun _ => ζ⁻¹) (fun _ => ζ'⁻¹) i)
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) R) A κ b (s / 2) ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * ‖ζ' - ζ‖) *
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) B) A κ b s := by
  intro R
  unfold packet9TestedPositiveCoverMass
  simp only [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun q => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun legs => ENNReal.tsum_le_tsum fun x => ?_
  let d := q + 1
  let v : Item5RemainderSlot := ⟨List.ofFn e, 2 * d, legs, x⟩
  let K := packet9RemainderCutoffKernel G F τ (fun _ => True)
  let H := ∑ i : Fin (v.degree / 2), ‖item5ProductMark (fun _ => ζ⁻¹) (fun _ => ζ'⁻¹) i‖
  have hnorm : ‖K R v.word v.degree legs x‖ = H * ‖K B v.word v.degree legs x‖ := by
    apply (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (by unfold H; positivity)).mp
    rw [ENNReal.ofReal_mul (by unfold H; positivity)]
    simp only [ofReal_norm]
    rw [packet9RemainderCutoffKernel_enorm G F τ _ R v,
      packet9RemainderCutoffKernel_enorm G F τ _ B v]
    simp only [R, H, Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_scale,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ofReal_norm, Finset.sum_mul]
  have hd : v.degree / 2 = d := by dsimp [v]; omega
  have hcast : (v.degree : ℝ) / 2 = d := by dsimp [v]; push_cast; ring
  have hH : H ≤ (d : ℝ) * ((4 / 3 : ℝ) ^ (d + 1) * ‖ζ' - ζ‖) := by
    unfold H
    calc
      _ ≤ ∑ _ : Fin (v.degree / 2), (4 / 3 : ℝ) ^ (v.degree / 2 + 1) * ‖ζ' - ζ‖ :=
        Finset.sum_le_sum fun i _ => ratioCarry_single_le i hζ hζ' hi hi'
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hd, nsmul_eq_mul]
  have hhead : H * (s / 2) ^ d ≤ ((4 / 3 : ℝ) * ‖ζ' - ζ‖) * s ^ d := by
    refine (mul_le_mul_of_nonneg_right hH (by positivity)).trans ?_
    calc
      _ = ((d : ℝ) * (2 / 3 : ℝ) ^ d) * (((4 / 3 : ℝ) * ‖ζ' - ζ‖) * s ^ d) := by
        have hscale : (4 / 3 : ℝ) ^ d * (s / 2) ^ d = ((2 / 3 : ℝ) * s) ^ d := by
          rw [← mul_pow]
          congr 1
          ring
        rw [pow_succ (4 / 3 : ℝ) d]
        calc
          _ = ((d : ℝ) * (4 / 3 : ℝ) * ‖ζ' - ζ‖) * ((4 / 3 : ℝ) ^ d * (s / 2) ^ d) := by ring
          _ = _ := by rw [hscale, mul_pow]; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (ratioCarry_count_le d)
  let X := Fin.append x (anchor ∘ e)
  let w t := Real.exp (κ * wickSpatialLength (wickSpatialSites t X))
  let p := ‖K B v.word v.degree legs x‖ * (b ^ v.degree / v.degree.factorial) * ∏ i, ‖A i (e i)‖
  have hp : 0 ≤ p := by unfold p; positivity
  have hjet : (s / 2) ^ jetWordOrder legs ≤ s ^ jetWordOrder legs :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hw : w (s / 2) ≤ w s := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (wickSpatialLength_sites_halve_le s hs X) hκ)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change ‖K R v.word v.degree legs x‖ * (b ^ v.degree / v.degree.factorial) *
      (s / 2) ^ ((v.degree : ℝ) / 2) * (s / 2) ^ jetWordOrder legs * w (s / 2) *
      (∏ i, ‖A i (e i)‖) ≤
    (4 / 3 : ℝ) * ‖ζ' - ζ‖ * (‖K B v.word v.degree legs x‖ * (b ^ v.degree / v.degree.factorial) *
      s ^ ((v.degree : ℝ) / 2) * s ^ jetWordOrder legs * w s * ∏ i, ‖A i (e i)‖)
  simp only [hnorm, hcast, Real.rpow_natCast]
  calc
    _ = p * (H * (s / 2) ^ d * (s / 2) ^ jetWordOrder legs * w (s / 2)) := by unfold p; ring
    _ ≤ p * (((4 / 3 : ℝ) * ‖ζ' - ζ‖) * s ^ d * s ^ jetWordOrder legs * w s) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hhead hjet (by positivity) (by positivity))
        hw (Real.exp_nonneg _) (by positivity)) hp
    _ = _ := by unfold p; ring

private theorem cutoffMass_trim_of_many_sources {G : KernelChart} (j : ℕ)
    (V : Item5RemainderSlot → Item5AddressFamily) (v : Item5RemainderSlot)
    (hv : 2 ≤ v.word.length) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    (v.trimFamily G j V).cutoffMass F w = (V v).cutoffMass F w := by
  classical
  rcases v with ⟨_ | ⟨e, _ | ⟨f, fs⟩⟩, n, l, x⟩
  · simp at hv
  · simp at hv
  · simp [Item5RemainderSlot.trimFamily, Item5AddressFamily.cutoffMass_bind,
      Item5RemainderSlot.probeWindow, Item5SourceTrimAddress.window,
      Item5RemainderSlot.canonicalProbe, Item5SourceTrimAddress.probe, Item5AddressFamily.cutoffMass_scale]

private theorem localPrepared_zero_of_many_sources {G : KernelChart} {j : ℕ} (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (v : Item5RemainderSlot) (hv : 2 ≤ v.word.length) :
    (Item5CenteredState.localState G).prepared H Γ v.word v.degree v.legs v.positions = 0 := by
  rcases v with ⟨_ | ⟨e, _ | ⟨f, fs⟩⟩, n, l, x⟩
  · simp at hv
  · simp at hv
  · simp [Item5CenteredState.prepared, Item5CenteredState.localState, KernelChart.sourceInput,
      sourceRGRawNormalize, sourceRGRawAdd]

/-- For a word with at least two sources the marked successor terms
outside the inherited carry are priced by the actual marked Wick
mass and the divisor variation. The source trim has one identity
column at these orders, so it adds no factor to either bound. -/
theorem packet9_testedMarkedOther_le_ratio_add_wick {G : KernelChart} {m : ℕ}
    (X Y : Item5PrimitivePrefix G) (j : ℕ) (hm : m ≠ 0)
    (F : Item5Cutoff) (τ : ℝ) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) :
    let s := infraredScale G.shell j
    let t := infraredScale G.shell (j + 1)
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    let ζ := 1 + (X.history j).2
    let ζ' := 1 + (Y.history j).2
    ζ ≠ 0 → ζ' ≠ 0 → ‖ζ⁻¹‖ ≤ 4 / 3 → ‖ζ'⁻¹‖ ≤ 4 / 3 →
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
      (fun v => v.trimFamily G j (packet9SuccessorOtherField X Y j true))) A κ b t ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * ‖ζ' - ζ‖) *
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) old) A κ b s +
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
        (fun v => X.addressFieldMarks Y j v old new marked)) A κ b t := by
  intro s t old new marked ζ ζ' hζ hζ' hI hI'
  let W (v : Item5RemainderSlot) := X.addressFieldMarks Y j v old new marked
  let U (v : Item5RemainderSlot) := v.trimFamily G j (packet9SuccessorOtherField X Y j true)
  let R (v : Item5RemainderSlot) := Item5AddressFamily.bind
    (fun _ => Finset.univ : Item5Cutoff → Finset (Fin (v.degree / 2))) fun i =>
      (old v).scale (item5ProductMark (fun _ => ζ⁻¹) (fun _ => ζ'⁻¹) i)
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ G.shell j
  have hmass (v : Item5RemainderSlot) (hv : 2 ≤ v.word.length) :
      let w := Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)
      (U v).cutoffMass F w = (R v).cutoffMass F w + (W v).cutoffMass F w := by
    intro w
    rw [show U v = v.trimFamily G j (packet9SuccessorOtherField X Y j true) by rfl,
      cutoffMass_trim_of_many_sources j _ v hv F w]
    let H : Hist j := fun i => X.history i.val
    let K : Hist j := fun i => Y.history i.val
    have h := packet9_successorOtherField_marked_mass X Y j v F τ
    change _ = ((∑ i : Fin (v.degree / 2), ‖item5ProductMark (fun _ => ζ⁻¹) (fun _ => ζ'⁻¹) i‖ₑ) *
      (old v).cutoffMass F w +
      ‖(Item5CenteredState.localState G).prepared K (Y.source j) v.word v.degree v.legs v.positions -
        (Item5CenteredState.localState G).prepared H (X.source j) v.word v.degree v.legs v.positions‖ₑ) +
      (W v).cutoffMass F w at h
    simpa only [R, Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_scale,
      ← Finset.sum_mul, localPrepared_zero_of_many_sources H _ v hv,
      localPrepared_zero_of_many_sources K _ v hv, sub_self, enorm_zero, add_zero] using h
  change packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) U) A κ b t ≤ _
  rw [testedCoverMass_eq_add F τ A κ b t U R W (fun q e l x =>
    hmass ⟨List.ofFn e, 2 * (q + 1), l, x⟩ (by simp only [List.length_ofFn]; omega))]
  apply add_le_add_left
  rw [ht]
  exact packet9_testedRatioRows_le old F τ A hκ hb hs hζ hζ' hI hI'

/-- On a word with at least two sources, the only divisor mark outside
the Wick rows is at the newly visited shell. Earlier switches keep
their current divisor, and the new switch uses the old full prefix. -/
theorem packet9_markedSuccessorMass_le_carry_ratio_wick
    {G : KernelChart} {m : ℕ} (Y P : Item5PrescribedExpansion G) (hm : m ≠ 0)
    (hY : SourceLaw Y.toPrimitive.initial) (hP : SourceLaw P.toPrimitive.initial)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (j : ℕ)
    {κ b τ ell : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hell : 0 < ell) (hell' : ell ≤ 1 / 192) :
    let X := P.toPrimitive
    let Y' := Y.toPrimitive
    let left : Option (Fin (j + 2)) → Item5PrimitivePrefix G
      | none => X
      | some t => X.replaceBefore Y' t.val
    let right : Option (Fin (j + 2)) → Item5PrimitivePrefix G
      | none => X.replaceBefore Y' 0
      | some t => X.replaceBefore Y' (t.val + 1)
    let t := infraredScale G.shell (j + 2)
    let ζ := fun Z : Item5PrimitivePrefix G => 1 + (Z.history (j + 1)).2
    (∀ Z ∈ ({X, Y'} : Set (Item5PrimitivePrefix G)), ζ Z ≠ 0 ∧ ‖(ζ Z)⁻¹‖ ≤ 4 / 3) →
    (∀ u : Option (Fin (j + 1)),
      ‖((right (u.map Fin.castSucc)).history (j + 1)).2‖ ≤ 1 - (2 : ℝ) ^ (-(2 * ell))) →
    packet9RouteBTailIncomingMass Y P A F κ b τ (j + 2) none ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(3 / 4 : ℝ))) * packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none +
      (ENNReal.ofReal ((4 / 3 : ℝ) * ‖ζ Y' - ζ X‖) *
        packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) (some (j + 2)) +
        ∑ u, packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
          (fun v => (left u).addressFieldMarks (right u) (j + 1) v ((left u).addressRemainder (j + 1))
            ((right u).addressRemainder (j + 1)) ((left u).addressRemainderChange (right u) (j + 1))))
          A κ b t) := by
  classical
  intro X Y' left right t ζ hguard hz
  let s := infraredScale G.shell (j + 1)
  let cover V a := packet9TestedPositiveCoverMass
    (packet9RemainderCutoffKernel G F τ (fun _ => True) V) A κ b a
  let ratio u := ENNReal.ofReal ((4 / 3 : ℝ) * ‖ζ (right u) - ζ (left u)‖) *
    cover ((left u).addressRemainder (j + 1)) s
  let wick u := cover (fun v => (left u).addressFieldMarks (right u) (j + 1) v
    ((left u).addressRemainder (j + 1)) ((right u).addressRemainder (j + 1))
    ((left u).addressRemainderChange (right u) (j + 1))) t
  have hleft u : ζ (left u) = ζ X := by
    cases u with
    | none => rfl
    | some i =>
      have hi : ¬ j + 1 < i.val := by have := i.isLt; omega
      simp only [ζ, left, Item5PrimitivePrefix.replaceBefore, hi, ite_false]
  have hright (u : Option (Fin (j + 2))) : ζ (right u) = ζ X ∨ ζ (right u) = ζ Y' := by
    cases u with
    | none => left; simp [ζ, right, Item5PrimitivePrefix.replaceBefore]
    | some i => dsimp only [ζ, right, Item5PrimitivePrefix.replaceBefore]; split <;> simp
  have hterm u : cover (fun v => v.trimFamily G (j + 1)
      (packet9SuccessorOtherField (left u) (right u) (j + 1) true)) t ≤ ratio u + wick u := by
    have h₁ : ζ (left u) ≠ 0 ∧ ‖(ζ (left u))⁻¹‖ ≤ 4 / 3 := by
      rw [hleft u]
      exact hguard X (by simp)
    have h₂ : ζ (right u) ≠ 0 ∧ ‖(ζ (right u))⁻¹‖ ≤ 4 / 3 := by
      rcases hright u with h | h <;> rw [h] <;> exact hguard _ (by simp)
    exact packet9_testedMarkedOther_le_ratio_add_wick (left u) (right u) (j + 1) hm
      F τ A hκ hb.le h₁.1 h₂.1 h₁.2 h₂.2
  have hsum :
      (∑ u, ratio u) = ENNReal.ofReal ((4 / 3 : ℝ) * ‖ζ Y' - ζ X‖) *
        packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) (some (j + 2)) := by
    let last := some (Fin.last (j + 1))
    rw [Finset.sum_eq_single last]
    · have hl : ζ (right last) = ζ Y' := by
        simp [last, ζ, right, Item5PrimitivePrefix.replaceBefore]
      unfold ratio
      rw [hl, hleft last]
      have hmin : min (j + 1) (j + 1) = j + 1 := min_self _
      simp only [last, left, Fin.val_last, cover, packet9RouteBTailIncomingMass, hmin, X, Y', s]
    · intro u _ hu
      have he : ζ (right u) = ζ X := by
        cases u with
        | none => simp [ζ, right, Item5PrimitivePrefix.replaceBefore]
        | some i =>
          have hi : i.val ≠ j + 1 := fun h => hu (congrArg some (Fin.ext h))
          have hi' : ¬ j + 1 < i.val + 1 := by have := i.isLt; omega
          simp only [ζ, right, Item5PrimitivePrefix.replaceBefore, hi', ite_false]
      simp only [ratio, he, hleft u, sub_self, norm_zero, mul_zero, ENNReal.ofReal_zero, zero_mul]
    · simp
  refine (packet9_markedSuccessorMass_le_carry_add_other Y P hY hP A F j hκ hb hell hell' hz).trans ?_
  apply add_le_add_right
  change (∑ u, cover (fun v => v.trimFamily G (j + 1)
    (packet9SuccessorOtherField (left u) (right u) (j + 1) true)) t) ≤ _ + ∑ u, wick u
  rw [← hsum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun u _ => hterm u)

/-- At order two and above the untouched successor terms outside the
normalized carry are exactly the complete untouched Wick mass. -/
theorem packet9_testedUnmarkedOther_eq_wick {G : KernelChart} {m : ℕ}
    (X Y : Item5PrimitivePrefix G) (j : ℕ) (hm : m ≠ 0)
    (F : Item5Cutoff) (τ : ℝ) (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (κ b : ℝ) :
    let t := infraredScale G.shell (j + 1)
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
      (fun v => v.trimFamily G j (packet9SuccessorOtherField X Y j false))) A κ b t =
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
        (fun v => X.addressFieldRows j v (X.addressRemainder j))) A κ b t := by
  intro t
  let U (v : Item5RemainderSlot) := v.trimFamily G j (packet9SuccessorOtherField X Y j false)
  let W (v : Item5RemainderSlot) := X.addressFieldRows j v (X.addressRemainder j)
  let K := packet9RemainderCutoffKernel G F τ (fun _ => True)
  let w := Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)
  unfold packet9TestedPositiveCoverMass
  refine tsum_congr fun q => tsum_congr fun e => tsum_congr fun l => tsum_congr fun x => ?_
  let v : Item5RemainderSlot := ⟨List.ofFn e, 2 * (q + 1), l, x⟩
  have hv : 2 ≤ v.word.length := by simpa only [v, List.length_ofFn] using (show 2 ≤ m + 1 by omega)
  have hne : v.word ≠ [] := fun h => by simp [h] at hv
  have h : ‖K U v.word v.degree l x‖ = ‖K W v.word v.degree l x‖ := by
    apply (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).mp
    simp only [ofReal_norm]
    rw [packet9RemainderCutoffKernel_enorm G F τ _ U v,
      packet9RemainderCutoffKernel_enorm G F τ _ W v]
    change (U v).cutoffMass F w = (W v).cutoffMass F w
    unfold U
    rw [cutoffMass_trim_of_many_sources j _ v hv F w]
    let H : Hist j := fun i => X.history i.val
    have hsplit := packet9_successorOtherField_unmarked_mass X Y j v hne F τ
    change _ = ‖(Item5CenteredState.localState G).prepared H (X.source j)
      v.word v.degree v.legs v.positions‖ₑ + (W v).cutoffMass F w at hsplit
    simpa only [localPrepared_zero_of_many_sources H _ v hv, enorm_zero, zero_add] using hsplit
  exact congrArg (fun a => ENNReal.ofReal (a * (b ^ v.degree / v.degree.factorial) *
    t ^ ((v.degree : ℝ) / 2) * t ^ jetWordOrder l *
    Real.exp (κ * wickSpatialLength (wickSpatialSites t (Fin.append x (anchor ∘ e)))) *
    ∏ i, ‖A i (e i)‖)) h

/-- A prescribed singleton local insertion has a tested trim bound
with a uniform column constant and one outgoing field-scale factor.
The ℓ¹ norm of the one source profile supplies its absolute anchor sum. -/
theorem packet9_testedSingletonLocalTrim_le (G : KernelChart) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
        ∀ (j : ℕ), G.sampler.Valid G.shell (j + 1) →
        ∀ (F : Item5Cutoff) (τ : ℝ) (A : Fin 1 → CoefficientRgEdge → ℂ) (b : ℝ), 0 < b →
        ∀ (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (C : ℝ),
        (∀ e v w, ‖Γ e v w‖ ≤ C) →
        let t := infraredScale G.shell (j + 1)
        let U (v : Item5RemainderSlot) := Item5AddressFamily.single
          ((Item5CenteredState.localState G).prepared H Γ v.word v.degree v.legs v.positions)
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
          (fun v => v.trimFamily G j U)) A κ b t ≤
          (∑' e, ‖A 0 e‖ₑ) * ENNReal.ofReal t *
            (K * ((Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C)))) := by
  obtain ⟨κ₀, hκ₀, hcolumns⟩ := Item5PositiveTrimColumn.tsum_weight_le_of_valid G
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, hcol⟩ := hcolumns κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro j hv F τ A b hb H Γ C hΓ t U
  let s := infraredScale G.shell j
  let cap := (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * C))
  let w := Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)
  let pull : Item5RelativeOccurrenceTransport U := fun _ _ _ => Equiv.refl Unit
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos G.shell.dStar.property (by positivity)
  have hhalf : t = s / 2 := infraredScale_succ G.shell j
  have hEnv : Env (item5RelativeOccurrenceRow U (pull 0) F w κ b s t) cap := by
    obtain ⟨M, hM, hsum⟩ := item5_relativePreparedLocal_env_of_activity (D := G) H Γ 0 κ b s C hΓ
    refine ⟨fun i => M i.1, ?_, ?_⟩
    · rintro u ⟨r, i⟩
      have hweight : r.weight κ b s t u ≤ r.weight κ b s s u := by
        rw [hhalf]
        have hdeg : (0 : ℝ) ≤ -engineeringDimension (r.1 + 2) 1 + (jetWordOrder r.2.2 : ℝ) := by
          unfold engineeringDimension
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) r.1, Nat.cast_nonneg (α := ℝ) (jetWordOrder r.2.2)]
        simpa only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] using
          r.weight_halve_le_of_le_exponent u κ b s 0 hb.le hs hdeg
      have hw : w [] [] [] = 1 := by simp [w, Item5AddressFamily.allSegmentsWeight]
      have hmem : pull 0 u r i ∈ (U (r.atAnchor u)).select F :=
        @Finset.mem_univ Unit inferInstance (pull 0 u r i)
      unfold item5RelativeOccurrenceRow
      dsimp only
      rw [ite_eq_left hmem]
      let p := r.atAnchor u
      change r.weight κ b s t u *
        (‖(Item5CenteredState.localState G).prepared H Γ p.word p.degree p.legs p.positions‖ₑ *
          w [] [] []) ≤ M r
      rw [hw, mul_one]
      exact (mul_le_mul_left hweight _).trans (hM u r)
    · rw [ENNReal.tsum_sigma']
      simpa [U, Item5AddressFamily.single, cap] using hsum
  let T (v : Item5RemainderSlot) := v.trimFamily G j U
  have hpin (u : Pt) : item5SourceAddressMassAtPin
      (fun v => (T v).cutoffMass F w) κ b t t 0 u ≤ K * cap :=
    item5TrimFamily_massAtPin_le_of_columnMass G j F U pull w κ b s t hb ht
      (hcol j hv b s hb hs hhalf.le 0 (F.1.sourceTrim j)) hEnv u
  have htest := packet9_testedCoverMass_le_of_pinMass
    (packet9RemainderCutoffKernel G F τ (fun _ => True) T) A ht hb.le 1 (K * cap)
    (fun i => Fin.elim0 i) (fun u => by
      simpa only [packet9RemainderCutoffKernel_enorm G F τ _ T] using hpin u)
  simpa only [one_pow, mul_one, Nat.zero_add, Nat.cast_one, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one, T, cap] using htest

/-- Every post-restart divisor row inherits the parity and singleton
zero-jet support of the untouched predecessor. The trim therefore
has unit tested bound on these rows, including at singleton order. -/
theorem packet9_testedTrimmedRatioRows_le {G : KernelChart} {m : ℕ}
    (X : Item5PrimitivePrefix G) (hX : SourceLaw X.initial) (j : ℕ)
    (F : Item5Cutoff) (τ : ℝ) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    {ζ ζ' : ℂ} (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0)
    (hi : ‖ζ⁻¹‖ ≤ 4 / 3) (hi' : ‖ζ'⁻¹‖ ≤ 4 / 3) :
    let s := infraredScale G.shell (j + 1)
    let t := infraredScale G.shell (j + 2)
    let B := X.addressRemainder (j + 1)
    let R (v : Item5RemainderSlot) := Item5AddressFamily.bind
      (fun _ => Finset.univ : Item5Cutoff → Finset (Fin (v.degree / 2))) fun i =>
        (B v).scale (item5ProductMark (fun _ => ζ⁻¹) (fun _ => ζ'⁻¹) i)
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
      (fun v => v.trimFamily G (j + 1) R)) A κ b t ≤
      ENNReal.ofReal ((4 / 3 : ℝ) * ‖ζ' - ζ‖) *
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) B) A κ b s := by
  classical
  intro s t B R
  let T (v : Item5RemainderSlot) := v.trimFamily G (j + 1) R
  let pull : Item5RelativeOccurrenceTransport R := fun q u slot =>
    Equiv.sigmaCongrRight (fun _ => G.item5PositiveAddressTransport.remainder X (j + 1) q u slot)
  let test (e : SourceWord) := if h : e.length = m + 1 then
    ∏ i : Fin (m + 1), ‖A i (e.get (Fin.cast h.symm i))‖ₑ else 0
  let w := Item5AddressFamily.allSegmentsWeight G τ (fun _ => True)
  have ht : 0 < t := div_pos G.shell.dStar.property (by positivity)
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have hTest (e : Fin (m + 1) → CoefficientRgEdge) : test (List.ofFn e) = ∏ i, ‖A i (e i)‖ₑ := by
    simp only [test, List.length_ofFn, dite_true, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self]
  have hmass (p : Item5RemainderSlot) (h : (B p).cutoffMass F w = 0) : (R p).cutoffMass F w = 0 := by
    simp only [R, Item5AddressFamily.cutoffMass_bind, Item5AddressFamily.cutoffMass_scale,
      h, mul_zero, Finset.sum_const_zero]
  have hOdd (e : CoefficientRgEdge) (es : SourceWord) n l x (hn : ¬ Even n) :
      (R ⟨e :: es, n, l, x⟩).cutoffMass F w = 0 :=
    hmass _ (X.addressRemainder_positive_cutoffMass_eq_zero_of_odd hX (j + 1) e es n l x hn F w)
  have hZero (e : CoefficientRgEdge) (l : Fin 2 → Fin 4) (x : Fin 2 → Pt) :
      (R ⟨[e], 2, fun i => (l i, JetMultiIndex.zero), x⟩).cutoffMass F w = 0 :=
    hmass _ (X.addressRemainder_bilinear_zeroJet_mass_eq_zero j F e l x w)
  have hTrim := packet9_testedPositiveTrim_sum_le_of_carrySupport G (j + 1) m F R pull w
    test hκ hb ht hOdd hZero
  simp only [packet9_testedPositiveTrim_tsum_eq_cutoffMass, packet9_testedPredecessor_tsum_eq_cutoffMass] at hTrim
  have hTOdd (e : Fin (m + 1) → CoefficientRgEdge) n l x (hn : ¬ Even n) :
      (T ⟨List.ofFn e, n, l, x⟩).cutoffMass F w = 0 := by
    rw [List.ofFn_succ]
    unfold T
    rw [Item5RemainderSlot.trimFamily_odd_source_mass G (j + 1) R F (e 0) _ n l x hn w]
    exact hOdd _ _ _ _ _ hn
  have hROdd (e : Fin (m + 1) → CoefficientRgEdge) n l x (hn : ¬ Even n) :
      (R ⟨List.ofFn e, n, l, x⟩).cutoffMass F w = 0 := by
    rw [List.ofFn_succ]
    exact hOdd _ _ _ _ _ hn
  rw [packet9_testedCoverMass_eq_relativeCutoff F τ (fun _ => True) T A test ht hb.le hTest hTOdd,
    packet9_testedCoverMass_eq_relativeCutoff F τ (fun _ => True) R A test ht hb.le hTest hROdd] at hTrim
  let a := ENNReal.ofReal (t ^ ((m + 1 : ℕ) - 2 : ℝ))
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht _)).ne'
  change a * _ ≤ a * _ at hTrim
  have hc : packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) T) A κ b t ≤
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True) R) A κ b t := by
    simpa only [← mul_assoc a⁻¹, ENNReal.inv_mul_cancel ha ENNReal.ofReal_ne_top, one_mul] using
      (mul_le_mul_right hTrim a⁻¹)
  refine hc.trans ?_
  rw [show t = s / 2 from infraredScale_succ _ _]
  exact packet9_testedRatioRows_le B F τ A hκ hb.le hs hζ hζ' hi hi'

end TiltedIsing.Impl.RG.Weak51
end
