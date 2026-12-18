-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRootedChildMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumSiblingRequest
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeBranch
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveMarkedChild

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedInitialPath
import Mathlib.Tactic

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedCurrent

/-! # Empty allocations in the original inherited vacuum cutoff -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- At positive shells an empty allocation in the vacuum sum reads
the same old-unit child mass as the ordinary branch. In particular
an untouched sibling can supply the current-shell endpoint tag. -/
theorem childMass_inheritedEmpty_eq_ordinary_of_current {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (hj : j ≠ 0)
    (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (hi : item5AllocationSlots owner i = [])
    (u : Pt)
    (z : (t : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (hH : Y.history j = X.history j)
    (hΓ : Y.source j = X.source j) (F : Item5Cutoff) (κ τ : ℝ)
    (keep : List (Option ℕ) → Prop) :
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
    let W := ENNReal.ofReal (Real.exp (κ * wickSpatialLength
      (wickSpatialSites (infraredScale D.shell j) S.endpointPositions)))
    childMass X Y j d u v F κ τ i keep =
      W * X.ordinaryInheritedChildMass Y j F τ keep d.family d.mask c k i p.1 := by
  intro v S p W
  let H : Hist j := fun t => X.history t.val
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let Q : Item5RemainderSlot := ⟨[], (d.family.words i).length,
    fun t => (p.1 ((d.family.words i).get t)).1, fun t => (p.1 ((d.family.words i).get t)).2⟩
  have hn : S.word = [] := by
    unfold S item5RootedBranchChildRequest
    rw [hi]
    rfl
  have hQ : Q = S := by
    have h := item5PinnedBranchEquiv_symm_childSlot d.family d.vacuumPivot owner u z x i
    change (⟨(item5PinnedBranchChildRequest d.family owner p i).word, Q.degree, Q.legs, Q.positions⟩ :
      Item5RemainderSlot) = S at h
    have he : (item5PinnedBranchChildRequest d.family owner p i).word = [] :=
      (congrArg Item5RemainderSlot.word h).trans hn
    rw [he] at h
    exact h
  let P := if i < k then Y else X
  let K : Hist j := fun t => P.history t.val
  have hK : K (Fin.last j) = H (Fin.last j) := by
    by_cases ht : i < k
    · simpa only [K, P, H, ht, ite_true, Fin.val_last] using hH
    · simp only [K, P, H, ht, ite_false]
  have hsrc : P.source j = X.source j := by
    by_cases ht : i < k <;> simp only [P, ht, ite_true, ite_false, hΓ]
  let C := c i = .regular ∧ d.mask i S.legs
  let N := ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ
  let E := (X.addressRemainderChange Y j S).cutoffMass F w
  let M := (P.addressRemainder j S).cutoffMass F w
  let L := (item5CenteredChild d.family d.mask
      ((Item5CenteredState.localState D).component H (X.source j) [] (c i)) i p.1).2
  let tags := if keep [some j] then (1 : ENNReal) else 0
  have htag : w [some j] [] [] = tags := by simp [w, tags, Item5AddressFamily.allSegmentsWeight]
  let localCoeff := (Item5CenteredState.localState D).childPart H (X.source j)
      S.word (c i) d.family d.mask i p.1 (.inr ())
  have hlocal : localCoeff = L := by
    simp only [localCoeff, L, Item5CenteredState.childPart, hn]
  have hOrd : X.ordinaryInheritedChildMass Y j F τ keep d.family d.mask c k i p.1 =
      if i = k then (if C then N else 0) * E
      else ‖L‖ₑ * tags + (if C then N else 0) * M := by
    let legsEq {A B : Item5RemainderSlot} (h : A = B) : HEq A.legs B.legs := h ▸ HEq.rfl
    have hl : Q.legs = S.legs := eq_of_heq (legsEq hQ)
    have hd : Q.degree = S.degree := congrArg Item5RemainderSlot.degree hQ
    have hE : (X.addressRemainderChange Y j Q).cutoffMass F w = E :=
      congrArg (fun T => (X.addressRemainderChange Y j T).cutoffMass F w) hQ
    have hM : (P.addressRemainder j Q).cutoffMass F w = M :=
      congrArg (fun T => (P.addressRemainder j T).cutoffMass F w) hQ
    change (if i = k then (if c i = .regular ∧ d.mask i Q.legs then
      ‖(1 + KernelChart.z H)⁻¹ ^ (Q.degree / 2)‖ₑ else 0) *
        (X.addressRemainderChange Y j Q).cutoffMass F w
      else ‖(item5CenteredChild d.family d.mask
        ((Item5CenteredState.localState D).component K (P.source j) [] (c i)) i p.1).2‖ₑ *
          w [some j] [] [] +
        (if c i = .regular ∧ d.mask i Q.legs then
          ‖(1 + KernelChart.z H)⁻¹ ^ (Q.degree / 2)‖ₑ else 0) *
            (P.addressRemainder j Q).cutoffMass F w) = _
    rw [hsrc, (Item5CenteredState.localState D).component_eq_of_last K H hK, hl, hd, hE, hM, htag]
  rw [hOrd]
  by_cases hik : i = k
  · subst k
    rw [childMass_inheritedSelected_eq_of_current X Y j d owner h c i z x hH hΓ u F κ τ keep,
      ite_eq_left rfl]
    change W * (if C then N * E else 0) = W * ((if C then N else 0) * E)
    split_ifs <;> simp
  · rw [childMass_inheritedSibling_eq_of_current X Y j d owner h c k i hik z x hH hΓ u F κ τ keep]
    have hsite : (if j ≠ 0 ∧ S.word = [] then [some j] else []) = [some j] := by
      simp [hj, hn]
    have hM : ((if i < k then Y.addressRemainder j else X.addressRemainder j) S).cutoffMass F w = M := by
      by_cases ht : i < k <;> simp only [M, P, ht, ite_true, ite_false]
    change W * ((if keep (if j ≠ 0 ∧ S.word = [] then [some j] else []) then ‖localCoeff‖ₑ else 0) +
        (if C then N * ((if i < k then Y.addressRemainder j else X.addressRemainder j) S).cutoffMass F w
          else 0)) = _
    rw [ite_eq_right hik, hsite, hlocal, hM]
    change W * ((if keep [some j] then ‖L‖ₑ else 0) + (if C then N * M else 0)) =
      W * (‖L‖ₑ * tags + (if C then N else 0) * M)
    unfold tags
    split_ifs <;> simp

/-- Recenter the ordinary child at its own field pivot. This equality
includes the normalization used in the vacuum engineering count, and
the right side depends on relative allocations and labels alone. -/
theorem childMass_inheritedEmpty_recenter_of_current {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (hj : j ≠ 0)
    (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (hi : item5AllocationSlots owner i = [])
    (u : Pt)
    (z : (t : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (hH : Y.history j = X.history j)
    (hΓ : Y.source j = X.source j) (F : Item5Cutoff) (κ τ b : ℝ) (hb : 0 ≤ b)
    (keep : List (Option ℕ) → Prop) :
    let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let a := d.family
    let s := infraredScale D.shell j
    let α t := (jetKernelOneStepRelativeOccurrence a d.vacuumPivot (fun i => (z i).1) t).1
    childRequestWeight S b s * childMass X Y j d u v F κ τ i keep =
      ENNReal.ofReal (sineBranchDegreeWeight b s (a.words i).length) *
        X.ordinaryPinnedBranchInput Y j F κ τ keep a d.mask c k i α (z i).1.val := by
  intro v S a s α
  let p := (item5PinnedBranchEquiv a d.vacuumPivot owner u).symm (z, x)
  let y := (z i).1.val
  let base := item5BranchAbsolutePivot u z x i
  let shifted := item5CentresForChild a i α y
  have hw : S.word = [] := by
    unfold S item5RootedBranchChildRequest
    rw [hi]
    rfl
  have hα : Prod.fst ∘ p.1 = α := by
    funext t
    obtain ⟨⟨q, l⟩, rfl⟩ := a.wordSlotsEquiv.surjective t
    change (p.1 ((a.words q).get l)).1 = (jetKernelOneStepRelativeOccurrence
      a d.vacuumPivot (fun i => (z i).1) ((a.words q).get l)).1
    rw [show p.1 ((a.words q).get l) = _ from
      item5PinnedBranchEquiv_symm_word a d.vacuumPivot owner u z x q l]
    unfold jetKernelOneStepRelativeOccurrence
    have ht : (⟨a.owner ((a.words q).get l), a.wordSlot ((a.words q).get l)⟩ :
        Σ w : Fin (r + 1), Fin (a.words w).length) = ⟨q, l⟩ :=
      a.wordSlotsEquiv.injective (a.get_wordSlot _)
    exact (congrArg (fun w : Σ q : Fin (r + 1), Fin (a.words q).length =>
      ((z w.1).1.val w.2).1) ht).symm
  have hpos : (Prod.snd ∘ p.1 ∘ (a.words i).get) = fun t => (y t).2 + base :=
    funext fun t => congrArg Prod.snd (item5PinnedBranchEquiv_symm_word a d.vacuumPivot owner u z x i t)
  have hmass := X.ordinaryInheritedChildMass_translate Y j F τ keep a d.mask c k i shifted base
  have hcongr := X.ordinaryInheritedChildMass_congr Y j F τ keep a d.mask c k i
    (z := p.1) (z' := fun t => ((shifted t).1, (shifted t).2 + base)) hα (by
      rw [hpos]
      funext t
      simp only [Function.comp_apply, shifted, item5CentresForChild_word])
  have hcover : wickSpatialLength (wickSpatialSites s S.endpointPositions) =
      wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y)) := by
    let S₀ : Item5RemainderSlot := ⟨[], (a.words i).length, Prod.fst ∘ y, fun t => (y t).2 + base⟩
    have hS : S = S₀ := by
      unfold S S₀ item5RootedBranchChildRequest
      rw [hi]
      rfl
    rw [hS, Item5RemainderSlot.endpointPositions_nil]
    exact wickSpatialLength_sites_translate s (Prod.snd ∘ y) base
  have hl : α ∘ (a.words i).get = S.legs := by
    refine (congrArg (fun f => f ∘ (a.words i).get) hα).symm.trans (funext fun t => ?_)
    have hfield := congrArg (fun v : JetLeg × Pt => v.1)
      (item5PinnedBranchEquiv_symm_word a d.vacuumPivot owner u z x i t)
    exact hfield
  rw [childMass_inheritedEmpty_eq_ordinary_of_current X Y j hj d owner h c k i hi u z x hH hΓ F κ τ keep]
  change childRequestWeight S b s *
      (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s S.endpointPositions))) *
        X.ordinaryInheritedChildMass Y j F τ keep a d.mask c k i p.1) = _
  rw [hcongr, hmass, hcover]
  let g := sineBranchDegreeWeight b s (a.words i).length
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg : 0 ≤ g :=
    div_nonneg (mul_nonneg (pow_nonneg hb _) (Real.rpow_nonneg hs.le _)) (Nat.cast_nonneg _)
  have he : childRequestWeight S b s =
      ENNReal.ofReal g * ENNReal.ofReal (s ^ jetWordOrder S.legs) := by
    rw [← ENNReal.ofReal_mul hg]
    unfold childRequestWeight g sineBranchDegreeWeight
    rw [hw, List.length_nil]
    have hdim : -engineeringDimension S.degree 0 = (S.degree : ℝ) / 2 - 2 := by
      unfold engineeringDimension
      ring
    rw [hdim]
    congr 1
    change b ^ S.degree / S.degree.factorial * s ^ ((S.degree : ℝ) / 2 - 2) * _ =
      b ^ S.degree * s ^ ((S.degree : ℝ) / 2 - 2) / S.degree.factorial * _
    ring
  unfold Item5PrimitivePrefix.ordinaryPinnedBranchInput
  dsimp only
  rw [he, hl, ENNReal.ofReal_mul (pow_nonneg hs.le _)]
  simp only [mul_assoc] <;> rfl

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
