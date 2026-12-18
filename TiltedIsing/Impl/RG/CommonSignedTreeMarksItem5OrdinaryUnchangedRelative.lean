-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedChild

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry

/-! # The unchanged ordinary cutoff at independent child pivots -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The positive tagged cutoff mass at one actual unchanged ordinary
Wick address, expressed as independently centered child inputs and
the complete signed Wick factor. The current links are paid once.
Each summand restricts exactly the child chosen to supply the tag. -/
theorem item5_ordinaryUnchangedBranch_tagged_le_relativeProduct
    {D : KernelChart} (X : Item5PrimitivePrefix D) {r q n j : ℕ}
    (hj : j ≠ 0)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (root : Fin (r + 1))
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
      ⟨fun u => u.elim0, h, z ∘ Fin.castAdd n, fun i _ => c i⟩
    let H : Hist j := fun i => X.history i.val
    let g := (X.paired j).value
    let w := Item5AddressFamily.allSegmentsWeight D τ
    let A := addr.addressChildren (D := D) H (X.source j) mask g l v (X.addressRemainder j)
    let wick := addr.wickFactor (D := D) H (X.source j) mask g l v
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let line i := ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ z) i).1 (wickLineSites h.2.val (Prod.snd ∘ z) i).2))
    let order := ∑ i, jetWordOrder (α ∘ (a.words i).get)
    ENNReal.ofReal ((s ^ order) / (t ^ jetWordOrder l)) *
      (ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
        A.cutoffMass F (w (fun ts => ∃ u ∈ ts, u ∈ tags))) ≤
      ‖wick‖ₑ * (∏ i, line i) *
        ∑ p, ∏ i, X.ordinaryPinnedBranchInput X j F κ τ (fun ts => i = p → ∃ u ∈ ts, u ∈ tags)
          a mask c (sibling i) i α (y i).val := by
  intro z l v α addr H g w A wick s t line order
  have hz : jetKernelOneStepOccurrences addr.2.2.1 l v = z := by
    funext i
    refine Fin.addCases (fun b => ?_) (fun b => ?_) i
    · simp [jetKernelOneStepOccurrences, addr]
    · simp [jetKernelOneStepOccurrences, l, v]
  have htag := addr.cutoffMass_tagged_le (D := D) H (X.source j) mask g l v
    (X.addressRemainder j) F τ tags
  dsimp only at htag
  rw [hz] at htag
  let L := w (fun _ => True) [] (item5WickLinks j h.2.val (Prod.snd ∘ z)) []
  let C (i : Fin (r + 1)) := ENNReal.ofReal (Real.exp (κ *
    wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z ∘ (a.words i).get))))
  let J (i : Fin (r + 1)) := ENNReal.ofReal (s ^ jetWordOrder (α ∘ (a.words i).get))
  have hsplit :
      A.cutoffMass F (w (fun ts => ∃ u ∈ ts, u ∈ tags)) ≤
      L * ‖wick‖ₑ * ∑ p, ∏ i,
        X.ordinaryInheritedChildMass X j F τ (fun ts => i = p → ∃ u ∈ ts, u ∈ tags)
          a mask c (sibling i) i z := by
    refine htag.trans_eq ?_
    apply congrArg (fun m : ENNReal => L * ‖wick‖ₑ * m)
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.prod_congr rfl
    intro i _
    exact Item5CenteredUnmarkedAddress.cutoffMass_child_eq_diagonalSibling X hj h mask c
      (sibling i) i (hsibling i) z F τ _
  have hjoin : ENNReal.ofReal (Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) * L ≤
      (∏ i, C i) * ∏ i, line i :=
    item5_ordinaryBranch_exp_mul_links_le D j a h (Prod.snd ∘ z) hκ τ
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
  let B (p i : Fin (r + 1)) := X.ordinaryInheritedChildMass X j F τ
    (fun ts => i = p → ∃ u ∈ ts, u ∈ tags) a mask c (sibling i) i z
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
          X.ordinaryPinnedBranchInput X j F κ τ (fun ts => i = p → ∃ u ∈ ts, u ∈ tags)
            a mask c (sibling i) i α (y i).val = (J i * C i) * B p i := by
        rw [X.ordinaryPinnedBranchInput_eq_of_spatial X j F κ τ _ a mask c (sibling i) i root pivot y x]
        have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        rw [ENNReal.ofReal_mul (pow_nonneg hs.le _)]
      simp_rw [hB, Finset.prod_mul_distrib, ← Finset.mul_sum]
      ac_rfl

end TiltedIsing.Impl.RG.Packet3
