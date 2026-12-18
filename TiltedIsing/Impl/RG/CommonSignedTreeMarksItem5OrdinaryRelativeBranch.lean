-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeChild

import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Child-pinned products of actual inherited ordinary cutoff rows -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Keep the complete label for the sine orientation and insert just
one child's relative positions. All other positions are immaterial
for that child's mass. -/
@[expose] noncomputable def item5CentresForChild {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (i : Fin (r + 1)) (α : Fin (q + q + n) → JetLeg)
    (y : Fin (a.words i).length → JetLeg × Pt) : Fin (q + q + n) → JetLeg × Pt :=
  fun k =>
    let v := a.wordSlotsEquiv.symm k
    (α k, if h : v.1 = i then (y (Fin.cast (congrArg (fun u => (a.words u).length) h) v.2)).2
      else 0)

/-- Inserting the positions leaves the requested original child word intact. -/
theorem item5CentresForChild_word {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (i : Fin (r + 1)) (α : Fin (q + q + n) → JetLeg)
    (y : Fin (a.words i).length → JetLeg × Pt) (p : Fin (a.words i).length) :
    (item5CentresForChild a i α y ((a.words i).get p)).2 = (y p).2 := by
  have he := a.wordSlotsEquiv.symm_apply_apply ⟨i, p⟩
  change a.wordSlotsEquiv.symm ((a.words i).get p) = ⟨i, p⟩ at he
  let pos (v : Σ u : Fin (r + 1), Fin (a.words u).length) : Pt :=
    if h : v.1 = i then (y (Fin.cast (congrArg (fun u => (a.words u).length) h) v.2)).2 else 0
  change pos (a.wordSlotsEquiv.symm ((a.words i).get p)) = _
  rw [he]
  simp [pos]

namespace Item5PrimitivePrefix

/-- The actual child mass in the recentered spatial product. The
engineering and factorial factors are still outside the pinned
position sum, while each child pays its own jet and joined weights. -/
@[expose] noncomputable def ordinaryPinnedBranchInput {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ : ℝ)
    (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i : Fin (r + 1))
    (α : Fin (q + q + n) → JetLeg) (y : Fin (a.words i).length → JetLeg × Pt) : ENNReal :=
  let s := infraredScale D.shell j
  ENNReal.ofReal (s ^ jetWordOrder (α ∘ (a.words i).get) *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ y)))) *
    X.ordinaryInheritedChildMass Y j F τ keep a mask c k i (item5CentresForChild a i α y)

/-- At the inverse spatial placement a recursive child is read at
its own field pivot. The center of each other child can move freely. -/
theorem ordinaryPinnedBranchInput_eq_of_spatial {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (F : Item5Cutoff) (κ τ : ℝ)
    (keep : List (Option ℕ) → Prop)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k i root : Fin (r + 1))
    (pivot : (v : Fin (r + 1)) → Fin (a.words v).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (x : {x : Fin (r + 1) → Pt // x root = 0}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let α := Prod.fst ∘ z
    let s := infraredScale D.shell j
    X.ordinaryPinnedBranchInput Y j F κ τ keep a mask c k i α (y i).val =
      ENNReal.ofReal (s ^ jetWordOrder (α ∘ (a.words i).get) *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z ∘ (a.words i).get)))) *
        X.ordinaryInheritedChildMass Y j F τ keep a mask c k i z := by
  intro z α s
  let u := item5CentresForChild a i α (y i).val
  have hx : (Prod.snd ∘ z ∘ (a.words i).get) =
      (fun t => ((y i).val t).2 + x.val i) := by
    funext t
    exact congrArg Prod.snd (jetKernelOneStepSpatialEquiv_symm_word a root pivot y x i t)
  have hm := X.ordinaryInheritedChildMass_translate Y j F τ keep a mask c k i u (x.val i)
  have hcongr := X.ordinaryInheritedChildMass_congr Y j F τ keep a mask c k i
    (z := z) (z' := fun t => ((u t).1, (u t).2 + x.val i)) rfl (by
      rw [hx]
      funext t
      simp only [Function.comp_apply, u, item5CentresForChild_word])
  unfold ordinaryPinnedBranchInput
  dsimp only
  rw [hx, wickSpatialLength_sites_translate, hcongr, hm]
  rfl

end Item5PrimitivePrefix

/-- The positive tagged cutoff mass at one actual inherited ordinary
Wick address, expressed as independently centered child inputs and
the complete signed Wick factor. The current links are paid once.
Each summand restricts exactly the child chosen to supply the tag. -/
theorem item5_ordinaryInheritedBranch_tagged_le_relativeProduct
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r q n j : ℕ}
    (hj : j ≠ 0) (hh : X.history j = Y.history j)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (c : Fin (r + 1) → Item5InputComponent) (k root : Fin (r + 1))
    (pivot : (v : Fin (r + 1)) → Fin (a.words v).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (x : {x : Fin (r + 1) → Pt // x root = 0}) (F : Item5Cutoff)
    {κ τ : ℝ} (hκ : 0 ≤ κ) (tags : Set (Option ℕ)) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm (y, x)).val
    let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
    let v := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
    let α := Prod.fst ∘ z
    let addr := Item5CenteredAddress.ordinaryInheritedAt h c k z
    let H : Hist j := fun i => X.history i.val
    let H' : Hist j := fun i => Y.history i.val
    let g := (X.paired j).value
    let w := Item5AddressFamily.allSegmentsWeight D τ
    let A := addr.addressChildren (D := D) H H' (X.source j) (Y.source j) mask g g l v
      (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)
    let wick := addr.wickFactor (D := D) H H' (X.source j) (Y.source j) mask g g l v
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let line i := ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ z) i).1 (wickLineSites h.2.val (Prod.snd ∘ z) i).2))
    let order := ∑ i, jetWordOrder (α ∘ (a.words i).get)
    ENNReal.ofReal ((s ^ order) / (t ^ jetWordOrder l)) *
      (ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s v))) *
        A.cutoffMass F (w (fun ts => ∃ u ∈ ts, u ∈ tags))) ≤
      ‖wick‖ₑ * (∏ i, line i) *
        ∑ p, ∏ i, X.ordinaryPinnedBranchInput Y j F κ τ (fun ts => i = p → ∃ u ∈ ts, u ∈ tags)
          a mask c k i α (y i).val := by
  intro z l v α addr H H' g w A wick s t line order
  have hz : jetKernelOneStepOccurrences addr.2.2.1 l v = z := by
    funext i
    refine Fin.addCases (fun b => ?_) (fun b => ?_) i
    · simp [jetKernelOneStepOccurrences, addr, Item5CenteredAddress.ordinaryInheritedAt]
    · simp [jetKernelOneStepOccurrences, l, v]
  have htag := addr.cutoffMass_tagged_le (D := D) H H' (X.source j) (Y.source j) mask g g l v
    (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j) F τ tags
  dsimp only at htag
  rw [hz] at htag
  let L := w (fun _ => True) [] (item5WickLinks j h.2.val (Prod.snd ∘ z)) []
  let C (i : Fin (r + 1)) := ENNReal.ofReal (Real.exp (κ *
    wickSpatialLength (wickSpatialSites s (Prod.snd ∘ z ∘ (a.words i).get))))
  let J (i : Fin (r + 1)) := ENNReal.ofReal (s ^ jetWordOrder (α ∘ (a.words i).get))
  have hsplit :
      A.cutoffMass F (w (fun ts => ∃ u ∈ ts, u ∈ tags)) ≤
      L * ‖wick‖ₑ * ∑ p, ∏ i,
        X.ordinaryInheritedChildMass Y j F τ (fun ts => i = p → ∃ u ∈ ts, u ∈ tags)
          a mask c k i z := by
    refine htag.trans_eq ?_
    apply congrArg (fun m : ENNReal => L * ‖wick‖ₑ * m)
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.prod_congr rfl
    intro i _
    have hsite : (if j ≠ 0 ∧ subword [] addr.1 i = [] ∧
          (decide (i = k) : Bool) = false then some j else none) =
        (if i = k then none else some j) := by
      by_cases hi : i = k <;> simp [hj, subword, hi]
    simp only [show addr.2.2.2.2 = .inl k from rfl, hsite]
    exact Item5CenteredAddress.cutoffMass_ordinaryInheritedChild_eq X Y hh h mask c k i z F τ _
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
  let B (p i : Fin (r + 1)) := X.ordinaryInheritedChildMass Y j F τ
    (fun ts => i = p → ∃ u ∈ ts, u ∈ tags) a mask c k i z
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
          X.ordinaryPinnedBranchInput Y j F κ τ (fun ts => i = p → ∃ u ∈ ts, u ∈ tags)
            a mask c k i α (y i).val = (J i * C i) * B p i := by
        rw [X.ordinaryPinnedBranchInput_eq_of_spatial Y j F κ τ _ a mask c k i root pivot y x]
        have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        rw [ENNReal.ofReal_mul (pow_nonneg hs.le _)]
      simp_rw [hB, Finset.prod_mul_distrib, ← Finset.mul_sum]
      ac_rfl

end TiltedIsing.Impl.RG.Packet3
