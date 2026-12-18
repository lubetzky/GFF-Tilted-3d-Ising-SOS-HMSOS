-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumSourcedSlice
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumChildBirth

import all TiltedIsing.Impl.RG.RouteBVacuumTestedChildren
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthPositiveLabels
import Mathlib.Tactic

/-! # Tested sourced child at the current scalar birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Absolute coefficient at the selected sourced child of a current
primitive switch. The prepared local difference and the ratio mark
carry their own original cutoffs. -/
@[expose] noncomputable def packet9SourcedBirthCutoffInput
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) : SourceWord → Raw :=
  let H (Z : Item5PrimitivePrefix D) : Hist j := fun k => Z.history k.val
  let V (Z : Item5PrimitivePrefix D) := (Item5CenteredState.localState D).prepared (H Z) (Z.source j)
  let N (Z : Item5PrimitivePrefix D) (n : ℕ) := (1 + KernelChart.z (H Z))⁻¹ ^ (n / 2)
  let R := packet9RemainderCutoffKernel D F τ keep (X.addressRemainder j)
  fun e n l p =>
      (((if keep [] then ‖V Y e n l p - V X e n l p‖ else 0) +
        ‖(N Y n - N X n) * R e n l p‖ : ℝ) : ℂ)

/-- The selected sourced child at the current chronological switch uses
the tested slice of the prepared local difference and the old cutoff
remainder with its divisor difference. Both contributions are read on
the original mask and the same restored ordered source subword. -/
theorem packet9_vacuumBirthSourcedChild_eq_testedSlice
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrimitivePrefix D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent) (i : Fin (r + 1))
    (z : (t : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) (u : Pt)
    (F : Item5Cutoff) (κ τ : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) (hc : c i = .regular) :
    let X := P.replaceBefore Q j
    let Y := P.replaceBefore Q (j + 1)
    let U := packet9SourcedBirthCutoffInput X Y j F τ keep
    let s := infraredScale D.shell j
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl i⟩, z, x⟩
    S.word ≠ [] →
    Item5VacuumRootedLabel.childRequestWeight S b s *
      Item5VacuumRootedLabel.childMass X Y j d u v F κ τ i keep =
        ENNReal.ofReal (s ^ ((S.word.length : ℝ) - 2)) *
          packet9VacuumSourcedSlice d owner i U κ b s (item5BranchAbsolutePivot u z x i) (z i) := by
  intro X Y U s S v hw
  let H (Z : Item5PrimitivePrefix D) : Hist j := fun k => Z.history k.val
  let V (Z : Item5PrimitivePrefix D) := (Item5CenteredState.localState D).prepared (H Z) (Z.source j)
  let N (Z : Item5PrimitivePrefix D) (n : ℕ) := (1 + KernelChart.z (H Z))⁻¹ ^ (n / 2)
  let R := packet9RemainderCutoffKernel D F τ keep (X.addressRemainder j)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
  let W := Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))
  let L (Z : Item5PrimitivePrefix D) :=
    (Item5CenteredState.localState D).childPart (H Z) (Z.source j) S.word (c i) d.family d.mask i p.1 (.inr ())
  have hL (Z : Item5PrimitivePrefix D) :
      L Z = if d.mask i S.legs then V Z S.word S.degree S.legs S.positions else 0 := by
    unfold L
    rw [hc]
    exact sourcedChild_local_eq j d owner i z x u (H Z) (Z.source j) hw
  rw [Item5VacuumRootedLabel.childMass_at_birth_eq_local_add_ratio P Q j d owner h c i z x u F κ τ keep,
    packet9VacuumSourcedSlice_eq_childRequest d owner i U κ b s u z x]
  change Item5VacuumRootedLabel.childRequestWeight S b s * (ENNReal.ofReal W *
    ((if keep [] then ‖L Y - L X‖ₑ else 0) +
      if c i = .regular ∧ d.mask i S.legs then
        ‖N Y S.degree - N X S.degree‖ₑ *
          (X.addressRemainder j S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) else 0)) =
    ENNReal.ofReal (s ^ ((S.word.length : ℝ) - 2)) *
      (if d.mask i S.legs then ENNReal.ofReal (‖U S.word S.degree S.legs S.positions‖ *
        (b ^ S.degree / S.degree.factorial) * s ^ ((S.degree : ℝ) / 2) * s ^ jetWordOrder S.legs * W) else 0)
  rw [hL, hL, hc]
  by_cases hm : d.mask i S.legs
  · simp only [hm, true_and, ite_true]
    let f := b ^ S.degree / S.degree.factorial
    let t := s ^ ((S.degree : ℝ) / 2)
    let w := s ^ ((S.word.length : ℝ) - 2)
    let g := s ^ jetWordOrder S.legs
    let a := if keep [] then ‖V Y S.word S.degree S.legs S.positions -
      V X S.word S.degree S.legs S.positions‖ else 0
    let q := ‖(N Y S.degree - N X S.degree) * R S.word S.degree S.legs S.positions‖
    have ha : 0 ≤ a := by unfold a; split <;> positivity
    have hA : (if keep [] then ‖V Y S.word S.degree S.legs S.positions -
        V X S.word S.degree S.legs S.positions‖ₑ else 0) = ENNReal.ofReal a := by
      by_cases hk : keep [] <;> simp [a, hk, ofReal_norm]
    have hQ : ‖N Y S.degree - N X S.degree‖ₑ *
        (X.addressRemainder j S).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) =
        ENNReal.ofReal q := by
      rw [← packet9RemainderCutoffKernel_enorm D F τ keep (X.addressRemainder j) S]
      exact (enorm_mul _ _).symm.trans (ofReal_norm _).symm
    have hU : ‖U S.word S.degree S.legs S.positions‖ = a + q :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg (add_nonneg ha (norm_nonneg _)))
    have hWeight : Item5VacuumRootedLabel.childRequestWeight S b s = ENNReal.ofReal (f * (t * w) * g) := by
      have he : -engineeringDimension S.degree S.word.length =
          ((S.degree : ℝ) / 2) + ((S.word.length : ℝ) - 2) := by
        unfold engineeringDimension
        ring
      unfold Item5VacuumRootedLabel.childRequestWeight
      rw [he, Real.rpow_add hs]
    rw [hA, hQ, hU, hWeight, ← ENNReal.ofReal_add ha (norm_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    apply congrArg ENNReal.ofReal
    change f * (t * w) * g * (W * (a + q)) = w * ((a + q) * f * t * g * W)
    ring
  · by_cases hk : keep [] <;> simp [hm, hk]

/-- The canonical label sum of the sourced birth has a local term
supported on a singleton source and a ratio term on the old tested
input. The divisor difference is constant on the degree slice. -/
theorem packet9_sourcedBirthCutoffInput_testedLabelMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m n : ℕ)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (l : Fin n → JetLeg)
    {κ b s : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) :
    let H (Z : Item5PrimitivePrefix D) : Hist j := fun k => Z.history k.val
    let L := (Item5CenteredState.localState D).prepared (H X)
      (fun e v w => Y.source j e v w - X.source j e v w)
    let R := packet9RemainderCutoffKernel D F τ keep (X.addressRemainder j)
    let N (Z : Item5PrimitivePrefix D) := (1 + KernelChart.z (H Z))⁻¹ ^ (n / 2)
    packet9TestedCoverLabelMass (packet9SourcedBirthCutoffInput X Y j F τ keep) A κ b s l =
      (if keep [] then packet9TestedCoverLabelMass L A κ b s l else 0) +
        ‖N Y - N X‖ₑ * packet9TestedCoverLabelMass R A κ b s l := by
  classical
  intro H L R N
  have hcoeff (e : Fin (m + 1) → CoefficientRgEdge) (x : Fin n → Pt) :
      ‖packet9SourcedBirthCutoffInput X Y j F τ keep (List.ofFn e) n l x‖ =
        (if keep [] then ‖L (List.ofFn e) n l x‖ else 0) +
          ‖N Y - N X‖ * ‖R (List.ofFn e) n l x‖ := by
    let S : Item5RemainderSlot := ⟨List.ofFn e, n, l, x⟩
    have hw : S.word ≠ [] := by simp [S]
    have hlocal := Item5BranchPlacementLabel.prepared_sub_of_nonempty
      (D := D) (H X) (H Y) (X.source j) (Y.source j) S hw
    dsimp only [packet9SourcedBirthCutoffInput]
    rw [Complex.norm_real, Real.norm_of_nonneg (by split <;> positivity)]
    change (if keep [] then ‖(Item5CenteredState.localState D).prepared (H Y) (Y.source j)
        S.word n l x - (Item5CenteredState.localState D).prepared (H X) (X.source j)
        S.word n l x‖ else 0) + ‖(N Y - N X) * R S.word n l x‖ = _
    rw [hlocal, norm_mul]
  by_cases hk : keep []
  · simp only [hk, ite_true]
    unfold packet9TestedCoverLabelMass
    simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun e => tsum_congr fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply congrArg ENNReal.ofReal
    rw [hcoeff, if_pos hk]
    ring
  · simp only [hk, ite_false, zero_add]
    unfold packet9TestedCoverLabelMass
    simp only [← ENNReal.tsum_mul_left]
    refine tsum_congr fun e => tsum_congr fun x => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    apply congrArg ENNReal.ofReal
    rw [hcoeff, if_neg hk, zero_add]
    ring

end TiltedIsing.Impl.RG.Weak51
end
