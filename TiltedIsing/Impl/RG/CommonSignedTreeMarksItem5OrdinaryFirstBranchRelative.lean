-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstWickChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeBranch

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveSibling
import Mathlib.Tactic

/-! # Initial ordinary branches at their child pivots -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5PrimitivePrefix

/-- On the initial shell a diagonal regular sibling uses the masked
original endpoint family. The local part and incoming ratio vanish. -/
theorem ordinaryInheritedChildMass_initial_diagonal_eq
    {D : KernelChart} (X : Item5PrimitivePrefix D) (hz₀ : (X.history 0).2 = 0)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (k i : Fin (r + 1)) (hik : i ≠ k) (z : Fin (q + q + n) → JetLeg × Pt)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let l := fun v => (z ((a.words i).get v)).1
    let x := fun v => (z ((a.words i).get v)).2
    X.ordinaryInheritedChildMass X 0 F τ keep a mask (fun _ => .regular) k i z =
      if mask i l then (X.addressRemainder 0 ⟨[], (a.words i).length, l, x⟩).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) else 0 := by
  intro l x
  let H : Hist 0 := fun v => X.history v.val
  have hzero : KernelChart.z H = 0 := hz₀
  have hlocal := item5_localChild_ordinary_zero D H hzero (X.source 0) a mask i z
  unfold ordinaryInheritedChildMass
  simp only [ite_self, hik, ite_false, true_and]
  change ‖(Item5CenteredState.localState D).childPart H (X.source 0) []
      .regular a mask i z (.inr ())‖ₑ * _ + _ = _
  rw [hlocal, enorm_zero, zero_mul, zero_add]
  let K := (X.addressRemainder 0 ⟨[], (a.words i).length, l, x⟩).cutoffMass F
    (Item5AddressFamily.allSegmentsWeight D τ keep)
  change (if mask i l then ‖(1 + KernelChart.z H)⁻¹ ^ ((a.words i).length / 2)‖ₑ
    else 0) * K = (if mask i l then K else 0)
  by_cases hm : mask i l <;>
    simp only [hzero, add_zero, inv_one, one_pow, enorm_one, hm, ite_true, ite_false, one_mul, zero_mul]

end Item5PrimitivePrefix

/-- The positive tagged cutoff mass at one actual unchanged ordinary
Wick address, expressed as independently centered child inputs and
the complete signed Wick factor. The current links are paid once.
Each summand restricts exactly the child chosen to supply the tag. -/
theorem item5_ordinaryInitialBranch_tagged_le_relativeProduct
    {D : KernelChart} (X : Item5PrimitivePrefix D) {r q n : ℕ}
    (hz₀ : (X.history 0).2 = 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (root : Fin (r + 1))
    (sibling : Fin (r + 1) → Fin (r + 1)) (hsibling : ∀ i, i ≠ sibling i)
    (pivot : (v : Fin (r + 1)) → Fin (a.words v).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (x : {x : Fin (r + 1) → Pt // x root = 0}) (F : Item5Cutoff)
    {κ τ : ℝ} (hκ : 0 ≤ κ) (tags : Set (Option ℕ)) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let α := Prod.fst ∘ z
    let addr : Item5CenteredUnmarkedAddress a [] :=
      ⟨fun u => u.elim0, h, z ∘ Fin.castAdd n, fun _ _ => .regular⟩
    let H : Hist 0 := fun i => X.history i.val
    let g := (X.paired 0).value
    let w := Item5AddressFamily.allSegmentsWeight D τ
    let A := addr.addressChildren (D := D) H (X.source 0) mask g l v (X.addressRemainder 0)
    let wick := addr.wickFactor (D := D) H (X.source 0) mask g l v
    let s := infraredScale D.shell 0
    let t := infraredScale D.shell 1
    let line i := ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ z) i).1 (wickLineSites h.2.val (Prod.snd ∘ z) i).2))
    let order := ∑ i, jetWordOrder (α ∘ (a.words i).get)
    ENNReal.ofReal ((s ^ order) / (t ^ jetWordOrder l)) *
      (ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
        A.cutoffMass F (w (fun ts => ∃ u ∈ ts, u ∈ tags))) ≤
      ‖wick‖ₑ * (∏ i, line i) *
        ∑ p, ∏ i, X.ordinaryPinnedBranchInput X 0 F κ τ (fun ts => i = p → ∃ u ∈ ts, u ∈ tags)
          a mask (fun _ => .regular) (sibling i) i α (y i).val := by
  intro z l v α addr H g w A wick s t line order
  have hz : jetKernelOneStepOccurrences addr.2.2.1 l v = z := by
    funext i
    refine Fin.addCases (fun b => ?_) (fun b => ?_) i
    · simp [jetKernelOneStepOccurrences, addr]
    · simp [jetKernelOneStepOccurrences, l, v]
  have hzero : KernelChart.z H = 0 := hz₀
  have htag := addr.cutoffMass_initial_tagged_le (D := D) H hzero (X.source 0) mask g l v
    (fun _ => rfl) (X.addressRemainder 0) F τ tags
  dsimp only at htag
  rw [hz] at htag
  let L := w (fun _ => True) [] (item5WickLinks 0 h.2.val (Prod.snd ∘ z)) []
  let C (i : Fin (r + 1)) := ENNReal.ofReal (Real.exp (κ *
    wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z ∘ (a.words i).get))))
  let J (i : Fin (r + 1)) := ENNReal.ofReal (s ^ jetWordOrder (α ∘ (a.words i).get))
  have hsplit :
      A.cutoffMass F (w (fun ts => ∃ u ∈ ts, u ∈ tags)) ≤
      L * ‖wick‖ₑ * ∑ p, ∏ i,
        X.ordinaryInheritedChildMass X 0 F τ (fun ts => i = p → ∃ u ∈ ts, u ∈ tags)
          a mask (fun _ => .regular) (sibling i) i z := by
    refine htag.trans_eq ?_
    apply congrArg (fun m : ENNReal => L * ‖wick‖ₑ * m)
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.prod_congr rfl
    intro i _
    have hi := X.ordinaryInheritedChildMass_initial_diagonal_eq hz₀ a mask (sibling i) i
      (hsibling i) z F τ (fun ts => i = p → ∃ u ∈ ts, u ∈ tags)
    dsimp only at hi
    rw [hi]
    simp only [Item5CenteredUnmarkedAddress.childSlot, hz, subword, List.length_nil,
      List.ofFn_zero, List.filterMap_nil]
  have hjoin : ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) * L ≤
      (∏ i, C i) * ∏ i, line i :=
    item5_ordinaryBranch_exp_mul_links_le D 0 a h (Prod.snd ∘ z) hκ τ
  have hjets : ENNReal.ofReal (s ^ order) = ∏ i, J i := by
    unfold order J
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by
      have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      positivity), Finset.prod_pow_eq_pow_sum]
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hfactor :
      ENNReal.ofReal (s ^ order / t ^ jetWordOrder l) *
        ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) =
      (∏ i, J i) * ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) := by
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hp : 0 ≤ s ^ order / t ^ jetWordOrder l := by positivity
    rw [ENNReal.ofReal_mul (pow_nonneg ht.le _), ← mul_assoc,
      ← ENNReal.ofReal_mul hp, div_mul_cancel₀ _ (pow_ne_zero _ ht.ne'), hjets]
  let B (p i : Fin (r + 1)) := X.ordinaryInheritedChildMass X 0 F τ
    (fun ts => i = p → ∃ u ∈ ts, u ∈ tags) a mask (fun _ => .regular) (sibling i) i z
  calc
    _ ≤ (∏ i, J i) *
        (ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) * L) *
        (‖wick‖ₑ * ∑ p, ∏ i, B p i) := by
      rw [← mul_assoc, hfactor]
      exact (mul_le_mul_right hsplit _).trans_eq (by ac_rfl)
    _ ≤ (∏ i, J i) * ((∏ i, C i) * ∏ i, line i) *
        (‖wick‖ₑ * ∑ p, ∏ i, B p i) := mul_le_mul' (mul_le_mul_right hjoin _) le_rfl
    _ = _ := by
      have hB (p i : Fin (r + 1)) :
          X.ordinaryPinnedBranchInput X 0 F κ τ (fun ts => i = p → ∃ u ∈ ts, u ∈ tags)
            a mask (fun _ => .regular) (sibling i) i α (y i).val = (J i * C i) * B p i := by
        rw [X.ordinaryPinnedBranchInput_eq_of_spatial X 0 F κ τ _ a mask (fun _ => .regular) (sibling i) i root pivot y x]
        have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        rw [ENNReal.ofReal_mul (pow_nonneg hs.le _)]
      simp_rw [hB, Finset.prod_mul_distrib, ← Finset.mul_sum]
      ac_rfl

end TiltedIsing.Impl.RG.Packet3
