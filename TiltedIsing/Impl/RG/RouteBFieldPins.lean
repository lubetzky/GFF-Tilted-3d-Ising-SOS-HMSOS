-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBFieldParent

import TiltedIsing.Impl.RG.RouteBFieldSourcedSlice
import TiltedIsing.Impl.RG.RouteBVacuumTestedParent

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredEvaluator
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentGate
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestAssembly
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import Mathlib.Tactic

/-! # Separate the positive-field parent line prices before summing pivots -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The orientations selected by a positive-field Wick component use
only its relative field labels and the original ordered allocation. -/
@[expose] noncomputable def packet9FieldOrientations
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (owner : Fin (m + 1) → Fin (r + 2)) (c : Fin (r + 2) → Item5InputComponent)
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (i : Fin (r + 2)) : Option (WickSineLeaf d.family i) :=
  (item5CenteredChild d.family d.mask
    ((Item5CenteredState.localState D).component (fun a : Fin (j + 1) => X.history a.val)
      (X.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i
    (fun a => ((jetKernelOneStepRelativeOccurrence d.family pivot (fun i => (z i).1) a).1, 0))).1

/-- Divide a relative parent-line entry by its two endpoint jet prices.
The displacement and the field labels are those of the same Wick line. -/
@[expose] noncomputable def packet9FieldNormalizedLine
    {D : KernelChart} {r q n : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (pivot : ∀ i, Fin (a.words i).length) (root : Fin (r + 1)) (h : ChannelIx a)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (L : ∀ i, Option (WickSineLeaf a i)) (rate M : ℝ)
    (v : {v : Fin (r + 1) // v ≠ root}) (u : Pt) : ℝ :=
  let s := infraredScale D.shell j
  let B := jetKernelOneStepParentBlackSlot a h root v
  let W := jetKernelOneStepParentWhiteSlot a h root v
  let E := jetKernelOneStepParentEndpoints a h root pivot y v u
  let cost i := item5CenteredLegCost (M * s) s (wickSineAxis L i)
    (jetKernelOneStepRelativeOccurrence a pivot y i).1
  (‖sineWickCovariance (X.paired j).value (wickSineAxis L B) (wickSineAxis L W) E.1 E.2‖ *
      jetKernelOneStepLineWeight rate s (E.1.2 - E.2.2)) / (cost B * cost W)

private theorem fieldParentLine_read
    {D : KernelChart} {r n q : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (pivot : ∀ i, Fin (a.words i).length) (root : Fin (r + 1)) (h : ChannelIx a)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot)
    (L : ∀ i, Option (WickSineLeaf a i))
    {rate κWide c₁ cΓ M θ : ℝ} (hRate : rate ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) κWide c₁ cΓ M)
    (haxes : D.loc = .sine ∧ 0 < j ∨ ∀ i, L i = none)
    (v : {v : Fin (r + 1) // v ≠ root}) :
    let s := infraredScale D.shell j
    let α i := (jetKernelOneStepRelativeOccurrence a pivot y i).1
    let cost i := item5CenteredLegCost (M * s) s (wickSineAxis L i) (α i)
    let B := jetKernelOneStepParentBlackSlot a h root v
    let W := jetKernelOneStepParentWhiteSlot a h root v
    let raw u :=
      let E := jetKernelOneStepParentEndpoints a h root pivot y v u
      ‖sineWickCovariance (X.paired j).value (wickSineAxis L B) (wickSineAxis L W) E.1 E.2‖ *
        jetKernelOneStepLineWeight rate s (E.1.2 - E.2.2)
    let price := cost B * cost W
    let row := packet9FieldNormalizedLine X j a pivot root h y L rate M v
    (∀ u, 0 ≤ row u ∧ raw u = price * row u) ∧
      (Summable row ∧ (∑' u, row u) ≤ c₁ / s) ∧
      ∀ u, row u ≤ (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ := by
  intro s α cost B W raw price row
  have hv : D.loc = .sine ∧ 0 < j ∨ wickSineAxis L B = none ∧ wickSineAxis L W = none :=
    haxes.imp_right fun hL => by
      simp only [wickSineAxis, hL, Option.bind_none, and_self]
  have hline := packet9_relativeParentRow_removeLegCosts j hRate hWide hθ hθ' h₁ hΓ hM hg
    a h root pivot y v
    (wickSineAxis L B) (wickSineAxis L W) hv
  dsimp only [B, W] at hline
  exact hline

/-- In a positive Wick branch, the parent's residual minor and the
outgoing fields pay the incoming jet factors. Only the normalized
relative parent rows are summed over pivots. A sourced pivot uses a
pointwise line price and an unsourced pivot uses the summed price. -/
theorem packet9_fieldParent_le_testedPivotRows
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent) (k : Fin (r + 2))
    (z : ∀ i, Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    {κ b t τ κWide c₁ cΓ M θ : ℝ}
    (hκ : 0 ≤ κ + τ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hts : t ≤ infraredScale D.shell j)
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) κWide c₁ cΓ M)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) :
    let s := infraredScale D.shell j
    let a := d.family
    let α i := (jetKernelOneStepRelativeOccurrence a pivot (fun i => (z i).1) i).1
    let H : Hist j := fun i => X.history i.val
    let L := packet9FieldOrientations X j d pivot owner c z
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 2)) => e.val.1)
      (fun e : ForestPair (Fin (r + 2)) => e.val.2) h.1.val
    let cost i := item5CenteredLegCost (M * s) s (wickSineAxis L i) (α i)
    let raw (v : {v : Fin (r + 2) // v ≠ owner 0}) u :=
      let E := jetKernelOneStepParentEndpoints a h (owner 0) pivot (fun i => (z i).1) v u
      let B := jetKernelOneStepParentBlackSlot a h (owner 0) v
      let W := jetKernelOneStepParentWhiteSlot a h (owner 0) v
      ‖sineWickCovariance (X.paired j).value (wickSineAxis L B) (wickSineAxis L W) E.1 E.2‖ *
        jetKernelOneStepLineWeight ((κ + τ) * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)
    let price v := cost (jetKernelOneStepParentBlackSlot a h (owner 0) v) *
      cost (jetKernelOneStepParentWhiteSlot a h (owner 0) v)
    let row := packet9FieldNormalizedLine X j a pivot (owner 0) h (fun i => (z i).1) L
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) M
    let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))
    (∀ v, (∀ u, 0 ≤ row v u) ∧ (Summable (row v) ∧ (∑' u, row v u) ≤ c₁ / s) ∧
      ∀ u, row v u ≤ (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) ∧
    ∀ x : {x : Fin (r + 2) → Pt // x (owner 0) = 0},
      rootedBranchFactor X Y j d pivot ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩ κ b t τ 0 ≤
        ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal E * ‖A‖ₑ) *
          ENNReal.ofReal ((cΓ * s) ^ (d.pairs - h.1.val.toList.length) *
            (∏ i, (L i).elim 1 (fun _ => M * s) * s ^ jetWordOrder (Prod.fst ∘ (z i).1.val)) *
            ∏ v, row v (x.val v.val - x.val (renormalizedAnchorParent G
              (wickSpanningTrees_isTree h.1.property).connected (owner 0) v))) := by
  intro s a α H L G cost raw price row A E
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have haxes := inheritedComponent_axes_of_selected d pivot owner c z H (X.source j) α hc
  have hrow (v : {v : Fin (r + 2) // v ≠ owner 0}) :
      (∀ u, 0 ≤ row v u ∧ raw v u = price v * row v u) ∧
      (Summable (row v) ∧ (∑' u, row v u) ≤ c₁ / s) ∧
      ∀ u, row v u ≤ (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ := by
    have hline := fieldParentLine_read X j a pivot (owner 0) h (fun i => (z i).1) L
      hRate hWide hθ hθ' h₁ hΓ hM hg haxes v
    dsimp only at hline
    exact hline
  refine ⟨fun v => ⟨fun u => ((hrow v).1 u).1, (hrow v).2⟩, ?_⟩
  intro x
  let Δ (v : {v : Fin (r + 2) // v ≠ owner 0}) :=
    x.val v.val - x.val (renormalizedAnchorParent G
      (wickSpanningTrees_isTree h.1.property).connected (owner 0) v)
  let B (i : Fin d.pairs) := Fin.castAdd d.external (Fin.castAdd d.pairs i)
  let W (i : Fin d.pairs) := Fin.castAdd d.external (Fin.natAdd d.pairs i)
  let R := (∏ i, cost (B (contractionResidualBlack h.2.val i))) *
    ∏ i, cost (W (contractionResidualWhite h.2.val i))
  let gram := (cΓ * s) ^ (d.pairs - h.1.val.toList.length)
  let e := t ^ jetWordOrder (α ∘ Fin.natAdd (d.pairs + d.pairs))
  have he : 0 ≤ E := by dsimp only [E]; positivity
  have hj := packet9_field_parentLegCosts_mul_outgoingJet_le d h pivot owner z L
    (mul_nonneg hM hs.le) hs.le ht hts
  change e * ((∏ v, price v) * R) ≤ _ at hj
  have hrows : (∏ v, raw v (Δ v)) = (∏ v, price v) * ∏ v, row v (Δ v) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ((hrow v).1 (Δ v)).2
  have hp := packet9_rootedFieldParent_le_relativeRows X Y j d pivot π owner h c k z x
    (κ := κ) (b := b) (t := t) (τ := τ) hκ hΓ hM hg hc
  dsimp only at hp
  let w := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
    (fun i => (z i).1, x)).val
  have hw (i) : (w i).1 = α i := by
    have hi := jetKernelOneStepSpatialEquiv_symm_occurrence a (owner 0) pivot
      (fun i => (z i).1) x i
    have hproj := congrArg (fun v : JetLeg × Pt => v.1) hi
    exact hproj
  let cost' i := item5CenteredLegCost (M * s) s (wickSineAxis L i) (w i).1
  have hcost : cost' = cost := by
    funext i
    exact congrArg (item5CenteredLegCost (M * s) s (wickSineAxis L i)) (hw i)
  change _ ≤ ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal (E * e) * ‖A‖ₑ) *
    ENNReal.ofReal (gram * ((∏ i, cost' (B (contractionResidualBlack h.2.val i))) *
      ∏ i, cost' (W (contractionResidualWhite h.2.val i))) * ∏ v, raw v (Δ v)) at hp
  rw [hcost] at hp
  change _ ≤ ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal (E * e) * ‖A‖ₑ) *
    ENNReal.ofReal (gram * R * ∏ v, raw v (Δ v)) at hp
  refine hp.trans ?_
  rw [hrows, ENNReal.ofReal_mul he]
  have hcombine : ENNReal.ofReal e * ENNReal.ofReal (gram * R * ((∏ v, price v) * ∏ v, row v (Δ v))) =
      ENNReal.ofReal (gram * (e * ((∏ v, price v) * R)) * ∏ v, row v (Δ v)) := by
    have he₀ : 0 ≤ e := pow_nonneg ht _
    rw [← ENNReal.ofReal_mul he₀]
    congr 1
    ac_rfl
  rw [show ((d.external.factorial : ENNReal)⁻¹ * (ENNReal.ofReal E * ENNReal.ofReal e) * ‖A‖ₑ) *
      ENNReal.ofReal (gram * R * ((∏ v, price v) * ∏ v, row v (Δ v))) =
      ((d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal E * ‖A‖ₑ) *
        (ENNReal.ofReal e * ENNReal.ofReal (gram * R * ((∏ v, price v) * ∏ v, row v (Δ v)))) by ac_rfl,
    hcombine]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hj (pow_nonneg (mul_nonneg hΓ hs.le) _))
    (Finset.prod_nonneg fun v _ => ((hrow v).1 (Δ v)).1)

/-- Sum the original positive Wick columns at a fixed restored placement.
The weighted requests factor after transport to their actual cutoffs.
The ordered profile factors remain on the restored edges. -/
theorem packet9_testedOriginalFieldColumns_le_rootedRequestSums
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (ht : 0 < t) (τ : ℝ) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
    let keep := fun _ : List (Option ℕ) => True
    let weight := ∏ i, ‖A i (p.2.val i)‖ₑ
    let row w := item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
      (D.item5PositiveAddressTransport.wick X Y j false m) F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b (infraredScale D.shell j) t u
      (originalColumn X Y j d a₀ w)
    (∑' w : (childFamily X Y j d a₀).Ix, row w * weight) ≤
      rootedBranchFactor X Y j d pivot v κ b t τ 0 *
        (∏ i, ∑' a, rootedRequestMass X Y j d pivot v F κ τ i keep u a) * weight := by
  intro a₀ p keep weight row
  let C := rootedBranchFactor X Y j d pivot v κ b t τ 0
  let I i := (rootedRequestFamily X Y j d pivot v 0 i).Ix
  let e : (childFamily X Y j d a₀).Ix ≃ ((i : Fin (r + 2)) → I i) :=
    Equiv.cast (childFamily_Ix_eq_rootedRequest X Y j d pivot v 0)
  let mass (i : Fin (r + 2)) (w : I i) := rootedRequestMass X Y j d pivot v F κ τ i keep u w
  have hrow (w : (childFamily X Y j d a₀).Ix) : row w ≤ C * ∏ i, mass i (e w i) := by
    have h := (originalColumn_row_le_rootedRequest_products
      X Y j d pivot v u F hκ hb ht τ ∅ w).1
    rw [rootedBranchFactor_eq_zeroAnchor] at h
    exact h
  have hsum : (∑' w : (childFamily X Y j d a₀).Ix, row w) ≤ C * ∏ i, ∑' a, mass i a := calc
    _ ≤ ∑' w : (childFamily X Y j d a₀).Ix, C * ∏ i, mass i (e w i) := ENNReal.tsum_le_tsum hrow
    _ = C * ∏ i, ∑' a, mass i a := by
      rw [ENNReal.tsum_mul_left, e.tsum_eq (fun w => ∏ i, mass i (w i)), tsum_requestProduct mass]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_left hsum weight

end TiltedIsing.Impl.RG.Weak51
end
