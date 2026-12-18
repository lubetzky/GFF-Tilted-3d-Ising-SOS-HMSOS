-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildColumns
public import TiltedIsing.Impl.RG.RouteBVacuumBirthSlice
public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedRequests

import all TiltedIsing.Impl.RG.RouteBFieldSourcedSlice
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthPositiveLabels
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestTable
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthSiblingLabels
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthVanishing

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioDegreeReserve
import Mathlib.Tactic

/-! # Read the fresh positive-field child on its original cutoff -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The selected sourced child at birth has its prepared local change
and old remainder with the divisor change, in the field colour units. -/
theorem packet9_fieldBirthSourcedRequest_pricedSlice
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (u : Pt) (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : v.2.2.2.1.1 k = .regular) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let S := rootedChildSlot d pivot v k u
    let s := infraredScale D.shell j
    let t := item5BranchAbsolutePivot u v.2.2.2.2.1 v.2.2.2.2.2 k
    let U := packet9SourcedBirthCutoffInput X Y j F τ keep
    S.word ≠ [] →
    ENNReal.ofReal ((b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) *
      s ^ jetWordOrder S.legs) *
      (∑' a, rootedRequestMass X Y j d pivot v F κ τ k keep u a) =
      packet9FieldSourcedSlice d pivot v.2.1 k U κ b s t (v.2.2.2.2.1 k) := by
  intro X Y S s t U hw
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let H (Z : Item5PrimitivePrefix D) : Hist j := fun a => Z.history a.val
  let L (Z : Item5PrimitivePrefix D) := rootedSiblingLocal D (H Z) (Z.source j) d pivot v k u
  let N (Z : Item5PrimitivePrefix D) := rootedSiblingFactor (H Z) d pivot v k u
  let R := X.addressRemainder j
  let R' := Y.addressRemainder j
  let M := X.addressRemainderChange Y j
  let B := rootedRequestFamily X Y j d pivot v u k
  have hzero : (M S).cutoffMass F w = 0 := by
    have h (a : (M S).Ix) : (M S).coefficient a = 0 :=
      P.coefficient_addressRemainderChange_eq_zero_at_birth Q j S a
    simp only [Item5AddressFamily.cutoffMass, h, enorm_zero, zero_mul, Finset.sum_const_zero]
  have hB : B.cutoffMass F w = (Item5AddressFamily.single (L Y - L X)).cutoffMass F w +
      ‖N Y - N X‖ₑ * (R S).cutoffMass F w := by
    have htable := rootedRequest_eq_birthChild X Y j d pivot v u k hk
    let req := [Item5ChildRequest.localTerm (L Y - L X),
      .oldRemainder S (N Y - N X), .markedRemainder S (N Y)]
    unfold B rootedRequestFamily
    rw [htable, Item5ChildRequest.addressList, Item5AddressFamily.cutoffMass_bind]
    change (∑ a : Fin 3, (Item5ChildRequest.addressFamily R R' M none (req.get a)).cutoffMass F w) = _
    rw [Fin.sum_univ_three, show req.get 0 = .localTerm (L Y - L X) from rfl,
      show req.get 1 = .oldRemainder S (N Y - N X) from rfl,
      show req.get 2 = .markedRemainder S (N Y) from rfl]
    simp only [Item5ChildRequest.addressFamily, Item5AddressFamily.cutoffMass_scale, hzero, mul_zero, add_zero]
  have hL (Z : Item5PrimitivePrefix D) : L Z =
      if d.mask k S.legs then (Item5CenteredState.localState D).prepared (H Z) (Z.source j)
        S.word S.degree S.legs S.positions else 0 :=
    rootedSiblingLocal_regular_of_nonempty (H Z) (Z.source j) d pivot v k u hc hw
  have hN (Z : Item5PrimitivePrefix D) : N Z =
      if d.mask k S.legs then (1 + KernelChart.z (H Z))⁻¹ ^ (S.degree / 2) else 0 := by
    simp only [N, rootedSiblingFactor, hc, true_and]
    rfl
  have hread : B.cutoffMass F w = if d.mask k S.legs then
      ‖U S.word S.degree S.legs S.positions‖ₑ else 0 := by
    rw [hB, hL X, hL Y, hN X, hN Y]
    by_cases hm : d.mask k S.legs
    · simp only [hm, ite_true]
      let localValue (Z : Item5PrimitivePrefix D) :=
        (Item5CenteredState.localState D).prepared (H Z) (Z.source j) S.word S.degree S.legs S.positions
      let ratioValue (Z : Item5PrimitivePrefix D) := (1 + KernelChart.z (H Z))⁻¹ ^ (S.degree / 2)
      let a := if keep [] then ‖localValue Y - localValue X‖ else 0
      let q := ‖(ratioValue Y - ratioValue X) *
        packet9RemainderCutoffKernel D F τ keep R S.word S.degree S.legs S.positions‖
      have hloc := Item5CenteredAddress.cutoffMass_localRequest_eq (D := D)
        (fun _ => .single 0) (fun _ => .single 0) (fun _ => .single 0) none
        (localValue Y - localValue X) F τ keep
      change (Item5AddressFamily.single (localValue Y - localValue X)).cutoffMass F w =
        (if keep [] then ‖localValue Y - localValue X‖ₑ else 0) at hloc
      have ha : 0 ≤ a := by unfold a; split <;> positivity
      have hA : (if keep [] then ‖localValue Y - localValue X‖ₑ else 0) = ENNReal.ofReal a := by
        by_cases hkeep : keep [] <;> simp [a, hkeep, ofReal_norm]
      have hQ : ‖ratioValue Y - ratioValue X‖ₑ * (R S).cutoffMass F w = ENNReal.ofReal q := by
        rw [← packet9RemainderCutoffKernel_enorm D F τ keep R S]
        exact (enorm_mul _ _).symm.trans (ofReal_norm _).symm
      have hU : ‖U S.word S.degree S.legs S.positions‖ = a + q :=
        (Complex.norm_real _).trans (Real.norm_of_nonneg (add_nonneg ha (norm_nonneg _)))
      change (Item5AddressFamily.single (localValue Y - localValue X)).cutoffMass F w +
        ‖ratioValue Y - ratioValue X‖ₑ * (R S).cutoffMass F w = _
      rw [hloc, hA, hQ, ← ENNReal.ofReal_add ha (norm_nonneg _), ← hU, ofReal_norm]
    · simp only [hm, ite_false, sub_self, enorm_zero, zero_mul, add_zero]
      simp [Item5AddressFamily.cutoffMass, Item5AddressFamily.single, w]
  have hsum := rootedRequestMass_tsum_eq_cutoffMass X Y j d pivot v F κ τ k keep u
  dsimp only at hsum
  rw [hsum]
  have hcover := item5_rootedBranch_childCover_eq d.family pivot v.2.1 u
    v.2.2.2.2.1 v.2.2.2.2.2 k s
  dsimp only at hcover
  let price := ENNReal.ofReal ((b ^ S.degree / S.degree.factorial) *
    s ^ ((S.degree : ℝ) / 2) * s ^ jetWordOrder S.legs)
  refine (congrArg (fun e => price *
    (ENNReal.ofReal (Real.exp (κ * wickSpatialLength e)) * B.cutoffMass F w)) hcover).trans ?_
  change _ * (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))) *
    B.cutoffMass F w) = _
  rw [hread]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht := fieldSourcedSlice_price d pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 k U κ 1 hb hs.le
  simpa only [one_mul] using ht

/-- The selected birth's tested degree slice keeps the local source
variation and charges its old-remainder ratio against the degree reserve. -/
theorem packet9_sourcedBirth_testedLabelMass_le_of_ratioBounds
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m n : ℕ) (F : Item5Cutoff)
    (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (l : Fin n → JetLeg)
    {κ b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    let H (Z : Item5PrimitivePrefix D) : Hist j := fun k => Z.history k.val
    let L := (Item5CenteredState.localState D).prepared (H X)
      (fun e v w => Y.source j e v w - X.source j e v w)
    let R := packet9RemainderCutoffKernel D F τ keep (X.addressRemainder j)
    let ζ := 1 + KernelChart.z (H X)
    let ξ := 1 + KernelChart.z (H Y)
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    packet9TestedCoverLabelMass (packet9SourcedBirthCutoffInput X Y j F τ keep) A κ b s l ≤
      (if keep [] then packet9TestedCoverLabelMass L A κ b s l else 0) +
        ENNReal.ofReal (18 * ‖ξ - ζ‖ * (17 / 16 : ℝ) ^ n) *
          ‖ζ⁻¹ ^ (n / 2)‖ₑ * packet9TestedCoverLabelMass R A κ b s l := by
  intro H L R ζ ξ hζ hξ hζ'
  rw [packet9_sourcedBirthCutoffInput_testedLabelMass X Y j m n F τ keep A l hb hs]
  refine add_le_add le_rfl (mul_le_mul_left ?_ _)
  rw [← ofReal_norm, ← ofReal_norm (ζ⁻¹ ^ (n / 2)), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  refine (item5_unaryRatio_power_le hζ hξ hζ' (n / 2)).trans ?_
  have hn : n / 2 + n / 2 ≤ n := by omega
  have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 17 / 16) hn
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (norm_nonneg _)

/-- A sourced sibling at birth uses the complete prepared input on its
own chronological side. The ordered child placement and cutoff agree
with the diagonal readout on that side. -/
theorem packet9_fieldBirthSiblingRequest_pricedSlice
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (k i : Fin (r + 2))
    (hk : v.2.2.2.1.2 = .inl k) (hik : i ≠ k)
    (u : Pt) (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : v.2.2.2.1.1 i = .regular) :
    let Z := if i < k then Y else X
    let S := rootedChildSlot d pivot v i u
    let H : Hist j := fun a => Z.history a.val
    let s := infraredScale D.shell j
    let t := item5BranchAbsolutePivot u v.2.2.2.2.1 v.2.2.2.2.2 i
    let U := packet9SourcedCutoffInput (D := D) H (Z.source j) F τ keep (Z.addressRemainder j)
    S.word ≠ [] → 1 + KernelChart.z H ≠ 0 →
    ENNReal.ofReal ((b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) *
      s ^ jetWordOrder S.legs) *
      (∑' a, rootedRequestMass X Y j d pivot v F κ τ i keep u a) =
        ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
          packet9FieldSourcedSlice d pivot v.2.1 i U κ b s t (v.2.2.2.2.1 i) := by
  intro Z S H s t U hw hζ
  rw [rootedRequestMass_birthSibling_tsum_eq_diagonal X Y j d pivot v k i hk hik F κ τ keep u]
  have h := packet9_fieldInheritedSourcedRequest_pricedSlice Z Z j d pivot v k i
    hk rfl rfl u F κ τ b hb keep hc hw hζ
  simpa only [hik, ite_false, ite_self] using h

end TiltedIsing.Impl.RG.Weak51
end
