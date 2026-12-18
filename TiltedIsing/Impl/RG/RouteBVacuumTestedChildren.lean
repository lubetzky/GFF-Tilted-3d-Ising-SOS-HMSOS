-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBTestedCover
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceChild

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeChildren
import Mathlib.Tactic

/-! # Tested sourced children of scalar mergers -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Absolute input coefficient for a sourced, unselected Wick child.
The local contribution carries the inverse of the normalization pulled
outside the child weight. The remainder uses its original finite cutoff
and segment filter. -/
@[expose] noncomputable def packet9SourcedCutoffInput
    {D : KernelChart} {j : ℕ} (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (B : Item5RemainderSlot → Item5AddressFamily) : SourceWord → Raw :=
  fun e n l x =>
    (((if keep [] then ‖(1 + KernelChart.z H) ^ (n / 2)‖ *
      ‖(Item5CenteredState.localState D).prepared H Γ e n l x‖ else 0) +
      ‖packet9RemainderCutoffKernel D F τ keep B e n l x‖ : ℝ) : ℂ)

private theorem sourcedCutoffInput_read
    {D : KernelChart} {j : ℕ} (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (B : Item5RemainderSlot → Item5AddressFamily) (S : Item5RemainderSlot)
    (hζ : 1 + KernelChart.z H ≠ 0) :
    ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
      ‖packet9SourcedCutoffInput (D := D) H Γ F τ keep B S.word S.degree S.legs S.positions‖ₑ =
      (if keep [] then
        ‖(Item5CenteredState.localState D).prepared H Γ S.word S.degree S.legs S.positions‖ₑ
        else 0) +
      ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
        (B S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) := by
  let ζ := 1 + KernelChart.z H
  let z := ζ ^ (S.degree / 2)
  let a := (Item5CenteredState.localState D).prepared H Γ S.word S.degree S.legs S.positions
  let R := packet9RemainderCutoffKernel D F τ keep B S.word S.degree S.legs S.positions
  have hR : ‖R‖ₑ = (B S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) :=
    packet9RemainderCutoffKernel_enorm D F τ keep B S
  have hz : z ≠ 0 := pow_ne_zero _ hζ
  let t : ℝ := (if keep [] then ‖z‖ * ‖a‖ else 0) + ‖R‖
  have ht : 0 ≤ t := by unfold t; split <;> positivity
  change ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ * ‖(t : ℂ)‖ₑ =
    (if keep [] then ‖a‖ₑ else 0) + ‖ζ⁻¹ ^ (S.degree / 2)‖ₑ *
    (B S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)
  rw [inv_pow, ← hR, ← ofReal_norm (t : ℂ), Complex.norm_real, Real.norm_of_nonneg ht]
  unfold t
  rw [ENNReal.ofReal_add (by split <;> positivity) (norm_nonneg _), mul_add,
    ofReal_norm R]
  congr 1
  by_cases hk : keep []
  · rw [ite_eq_left hk, ite_eq_left hk, ENNReal.ofReal_mul (norm_nonneg _),
      ofReal_norm z, ofReal_norm a, ← mul_assoc, ← enorm_mul, inv_mul_cancel₀ hz, enorm_one, one_mul]
  · simp [hk]

private theorem sourcedChild_local_eq
    {D : KernelChart} {r m : ℕ} (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (i : Fin (r + 1))
    (z : (a : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner a)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (u : Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
    S.word ≠ [] →
    (Item5CenteredState.localState D).childPart H Γ S.word .regular d.family d.mask i p.1 (.inr ()) =
      if d.mask i S.legs then
        (Item5CenteredState.localState D).prepared H Γ S.word S.degree S.legs S.positions
      else 0 := by
  intro S p hw
  let Q := item5PinnedBranchChildRequest d.family owner p i
  have hQ : Q = S := item5PinnedBranchEquiv_symm_childSlot d.family d.vacuumPivot owner u z x i
  have hlegs : Q.legs = S.legs :=
    eq_of_heq (show HEq Q.legs S.legs from hQ ▸ HEq.rfl)
  rw [Item5CenteredState.childPart_local_regular H Γ S.word hw]
  change (if d.mask i Q.legs then (Item5CenteredState.localState D).prepared H Γ
    S.word Q.degree Q.legs Q.positions else 0) = _
  exact if_congr (iff_of_eq (congrArg (d.mask i) hlegs))
    (congrArg (fun T : Item5RemainderSlot =>
      (Item5CenteredState.localState D).prepared H Γ S.word T.degree T.legs T.positions) hQ) rfl

private theorem sourcedChild_testedRead
    {D : KernelChart} {j : ℕ} (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (B : Item5RemainderSlot → Item5AddressFamily) (S : Item5RemainderSlot)
    (hζ : 1 + KernelChart.z H ≠ 0) (b s : ℝ) (hb : 0 ≤ b) (hs : 0 < s) :
    let N := ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ
    let U := packet9SourcedCutoffInput (D := D) H Γ F τ keep B
    Item5VacuumRootedLabel.childRequestWeight S b s *
      ((if keep [] then
        ‖(Item5CenteredState.localState D).prepared H Γ S.word S.degree S.legs S.positions‖ₑ
        else 0) + N * (B S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep)) =
      N * ENNReal.ofReal (s ^ ((S.word.length : ℝ) - 2)) *
        ENNReal.ofReal (‖U S.word S.degree S.legs S.positions‖ *
          (b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) * s ^ jetWordOrder S.legs) := by
  intro N U
  rw [← sourcedCutoffInput_read (D := D) H Γ F τ keep B S hζ]
  change Item5VacuumRootedLabel.childRequestWeight S b s *
      (N * ‖U S.word S.degree S.legs S.positions‖ₑ) = _
  unfold Item5VacuumRootedLabel.childRequestWeight
  have hdim : -engineeringDimension S.degree S.word.length =
      ((S.degree : ℝ) / 2) + ((S.word.length : ℝ) - 2) := by
    unfold engineeringDimension
    ring
  let a := ‖U S.word S.degree S.legs S.positions‖
  let f : ℝ := b ^ S.degree / S.degree.factorial
  let t := s ^ ((S.degree : ℝ) / 2)
  let w := s ^ ((S.word.length : ℝ) - 2)
  let v := s ^ jetWordOrder S.legs
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have ht : 0 ≤ t := Real.rpow_nonneg hs.le _
  have hw : 0 ≤ w := Real.rpow_nonneg hs.le _
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have ha : 0 ≤ a := norm_nonneg _
  rw [hdim, Real.rpow_add hs, ← ofReal_norm (U S.word S.degree S.legs S.positions)]
  change ENNReal.ofReal (f * (t * w) * v) * (N * ENNReal.ofReal a) =
    N * ENNReal.ofReal w * ENNReal.ofReal (a * f * t * v)
  rw [show ENNReal.ofReal (f * (t * w) * v) * (N * ENNReal.ofReal a) =
    N * (ENNReal.ofReal (f * (t * w) * v) * ENNReal.ofReal a) by ac_rfl,
    mul_assoc N, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hw]
  congr 2
  ring

/-- The untouched sibling of an inherited mark uses a single
tested coefficient with the original mask, spatial cover, source-order
price and normalization. -/
theorem packet9_vacuumInheritedSibling_eq_testedCoverCoefficient
    {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1)) (k : Fin (r + 1)) (hik : i ≠ k)
    (z : (a : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner a)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (hH : Y.history j = X.history j) (hΓ : Y.source j = X.source j)
    (u : Pt) (F : Item5Cutoff) (κ τ : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : c i = .regular) :
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let s := infraredScale D.shell j
    let H : Hist j := fun a => X.history a.val
    let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s S.endpointPositions)))
    let U := packet9SourcedCutoffInput (D := D) H (X.source j) F τ keep
      (if i < k then Y.addressRemainder j else X.addressRemainder j)
    S.word ≠ [] → 1 + KernelChart.z H ≠ 0 →
    Item5VacuumRootedLabel.childRequestWeight S b s *
      Item5VacuumRootedLabel.childMass X Y j d u v F κ τ i keep =
      if d.mask i S.legs then
        ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
        ENNReal.ofReal (s ^ ((S.word.length : ℝ) - 2)) *
        ENNReal.ofReal (‖U S.word S.degree S.legs S.positions‖ *
          (b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) *
          s ^ jetWordOrder S.legs) * W
      else 0 := by
  intro v S s H W U hw hζ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  rw [Item5VacuumRootedLabel.childMass_inheritedSibling_eq_of_current
    X Y j d owner h c k i hik z x hH hΓ u F κ τ keep]
  let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
  let N := ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ
  let mass := ((if i < k then Y.addressRemainder j else X.addressRemainder j) S).cutoffMass F
    (Item5AddressFamily.allSegmentsWeight D τ keep)
  change Item5VacuumRootedLabel.childRequestWeight S b s * (W *
    ((if keep (if j ≠ 0 ∧ S.word = [] then [some j] else []) then
      ‖(Item5CenteredState.localState D).childPart H (X.source j)
        S.word (c i) d.family d.mask i p.1 (.inr ())‖ₑ else 0) +
      if c i = .regular ∧ d.mask i S.legs then N * mass else 0)) = _
  have hlocal : (Item5CenteredState.localState D).childPart H (X.source j)
      S.word .regular d.family d.mask i p.1 (.inr ()) = if d.mask i S.legs then
      (Item5CenteredState.localState D).prepared H (X.source j) S.word S.degree S.legs S.positions else 0 :=
    sourcedChild_local_eq j d owner i z x u H (X.source j) hw
  simp only [hw, and_false, ite_false, hc, true_and]
  rw [hlocal]
  by_cases hm : d.mask i S.legs
  · simp only [hm, ite_true]
    rw [mul_left_comm _ W,
      sourcedChild_testedRead (D := D) H (X.source j) F τ keep (if i < k then Y.addressRemainder j else X.addressRemainder j) S hζ b s hb hs,
      mul_comm W]
  · by_cases ht : keep [] <;> simp [hm, ht]

/-- The new-side child of a line or cofactor birth uses a single
tested coefficient with the original mask, spatial cover, source-order
price and normalization. -/
theorem packet9_vacuumCovarianceChild_eq_testedCoverCoefficient
    {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1)) (k : Fin h.1.val.toList.length ⊕
      (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length)))
    (z : (a : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner a)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (u : Pt) (F : Item5Cutoff) (κ τ : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : c i = .regular) :
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let s := infraredScale D.shell j
    let H : Hist j := fun a => Y.history a.val
    let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites s S.endpointPositions)))
    let U := packet9SourcedCutoffInput (D := D) H (Y.source j) F τ keep
      (Y.addressRemainder j)
    S.word ≠ [] → 1 + KernelChart.z H ≠ 0 →
    Item5VacuumRootedLabel.childRequestWeight S b s *
      Item5VacuumRootedLabel.childMass X Y j d u v F κ τ i keep =
      if d.mask i S.legs then
        ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
        ENNReal.ofReal (s ^ ((S.word.length : ℝ) - 2)) *
        ENNReal.ofReal (‖U S.word S.degree S.legs S.positions‖ *
          (b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) *
          s ^ jetWordOrder S.legs) * W
      else 0 := by
  intro v S s H W U hw hζ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  rw [Item5VacuumRootedLabel.childMass_covariance_eq_new
    X Y j d owner h c i k z x u F κ τ keep]
  let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
  let N := ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ
  let mass := ((Y.addressRemainder j) S).cutoffMass F
    (Item5AddressFamily.allSegmentsWeight D τ keep)
  change Item5VacuumRootedLabel.childRequestWeight S b s * (W *
    ((if keep (if j ≠ 0 ∧ S.word = [] then [some j] else []) then
      ‖(Item5CenteredState.localState D).childPart H (Y.source j)
        S.word (c i) d.family d.mask i p.1 (.inr ())‖ₑ else 0) +
      if c i = .regular ∧ d.mask i S.legs then N * mass else 0)) = _
  have hlocal : (Item5CenteredState.localState D).childPart H (Y.source j)
      S.word .regular d.family d.mask i p.1 (.inr ()) = if d.mask i S.legs then
      (Item5CenteredState.localState D).prepared H (Y.source j) S.word S.degree S.legs S.positions else 0 :=
    sourcedChild_local_eq j d owner i z x u H (Y.source j) hw
  simp only [hw, and_false, ite_false, hc, true_and]
  rw [hlocal]
  by_cases hm : d.mask i S.legs
  · simp only [hm, ite_true]
    rw [mul_left_comm _ W,
      sourcedChild_testedRead (D := D) H (Y.source j) F τ keep (Y.addressRemainder j) S hζ b s hb hs,
      mul_comm W]
  · by_cases ht : keep [] <;> simp [hm, ht]

end TiltedIsing.Impl.RG.Weak51
end
