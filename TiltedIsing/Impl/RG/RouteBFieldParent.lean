-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestProduct
public import TiltedIsing.Impl.RG.RouteBParentChannel
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredEvaluator
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAnchorSum
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedSourceChannel
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedComponentGate

/-! # Route B parent rows with external fields -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- Separate the outgoing engineering factor from the inherited parent
channel at each restored tuple of Wick pivots (the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]).
The axes use the relative field labels, so changing the absolute
pivots only changes the arguments of the covariance. -/
theorem packet9_rootedFieldParent_eq_channel
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent) (k : Fin (r + 2))
    (z : (i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}) (κ b t τ : ℝ) :
    let s := infraredScale D.shell j
    let a := d.family
    let y := fun i => (z i).1
    let α i := (jetKernelOneStepRelativeOccurrence a pivot y i).1
    let H : Hist j := fun i => X.history i.val
    let L i := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
      (X.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i (fun i => (α i, 0))).1
    let w := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm (y, x)).val
    let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := ENNReal.ofReal (b ^ d.external / d.external.factorial *
      t ^ (-engineeringDimension d.external (m + 1)) *
      t ^ jetWordOrder (α ∘ Fin.natAdd (d.pairs + d.pairs)))
    rootedBranchFactor X Y j d pivot ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩ κ b t τ 0 =
      ((d.external.factorial : ENNReal)⁻¹ * E * ‖A‖ₑ) *
        ENNReal.ofReal (‖renormalizedVertexBBFChannel a
          (item5CenteredCovariance (X.paired j).value L w) h.1.val h.2.val‖ *
          ∏ i, Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
            (wickLineSites h.2.val (Prod.snd ∘ w) i).1
            (wickLineSites h.2.val (Prod.snd ∘ w) i).2)) := by
  intro s a y α H L w A E
  let p := (item5PinnedBranchEquiv a pivot owner 0).symm (z, x)
  let addr := item5BranchAddressAt owner p h c (.inl k)
  let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let f := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let g := X.paired j
  let H' : Hist j := fun i => Y.history i.val
  let raw := addr.wickFactor (D := D) H H' (X.source j) (Y.source j) d.mask
    g.value (Y.paired j).value l f
  let weight (v : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) :=
    ∏ i, Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ v) i).1
      (wickLineSites h.2.val (Prod.snd ∘ v) i).2)
  have hlabels : Prod.fst ∘ w = α := by
    funext i
    have he := congrArg (fun v : JetLeg × Pt => v.1)
      (jetKernelOneStepSpatialEquiv_symm_occurrence a (owner 0) pivot y x i)
    exact he
  have hraw : raw = addr.wickFactor (D := D) H H (X.source j) (X.source j) d.mask
      g.value g.value l f :=
    (addr.wickFactor_inherited_eq_channel (D := D) H H' (X.source j) (Y.source j) d.mask
      g.value (Y.paired j).value l f k rfl).trans
    (addr.wickFactor_inherited_eq_channel (D := D) H H (X.source j) (X.source j) d.mask
      g.value g.value l f k rfl).symm
  let L₀ (i : Fin (r + 2)) := (item5CenteredChild a d.mask
      ((Item5CenteredState.localState D).component H (X.source j)
        ((item5AllocationSlots owner i).map (z i).2) (c i)) i w).1
  have hL : L₀ = L := funext fun i =>
    item5_centeredChild_orientation_of_labels_eq a d.mask _ i _ _ (hlabels)
  have hw : ‖raw‖ * weight p.1 = ‖A‖ *
      (‖renormalizedVertexBBFChannel a
        (item5CenteredCovariance g.value L w) h.1.val h.2.val‖ * weight w) := by
    rw [hraw, ← hL]
    exact item5_rootedBranch_norm_inheritedWickFactor_mul_weight_eq (D := D)
      pivot owner 0 z x h c k H (X.source j) d.mask g (κ + τ) s
  have hfield : jetKernelOneStepOccurrences addr.2.2.1 l f = p.1 :=
    @placement_fields d.pairs d.external m 0 p
  have hl : l = α ∘ Fin.natAdd (d.pairs + d.pairs) := by
    have hp : Prod.fst ∘ p.1 = Prod.fst ∘ w := by
      have he := congrArg (Prod.fst ∘ ·) (item5PinnedBranchEquiv_symm_fields a pivot owner 0 z x)
      exact he
    exact congrArg (· ∘ Fin.natAdd (d.pairs + d.pairs)) (hp.trans hlabels)
  have he :
      let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
      let slot := ((rootedEquiv (u := 0) pivot).symm v).probeSlot
      ENNReal.ofReal (b ^ slot.degree / slot.degree.factorial *
        t ^ (-engineeringDimension slot.degree slot.word.length) * t ^ jetWordOrder slot.legs) = E := by
    dsimp only
    rw [rooted_probeSlot_eq d pivot]
    change ENNReal.ofReal (b ^ d.external / d.external.factorial *
      t ^ (-engineeringDimension d.external (List.ofFn p.2.val).length) * t ^ jetWordOrder l) = E
    rw [List.length_ofFn, hl]
  unfold rootedBranchFactor
  change (d.external.factorial : ENNReal)⁻¹ * _ *
    (‖raw‖ₑ * (∏ i, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ jetKernelOneStepOccurrences addr.2.2.1 l f) i).1
      (wickLineSites h.2.val (Prod.snd ∘ jetKernelOneStepOccurrences addr.2.2.1 l f) i).2)))) = _
  rw [he, hfield, enorm_mul_lineProd _ _ (fun _ => Real.exp_nonneg _)]
  change (d.external.factorial : ENNReal)⁻¹ * E * ENNReal.ofReal (‖raw‖ * weight p.1) = _
  rw [hw, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ← mul_assoc]
  rfl

/-- Keep the parent line at each nonroot pivot before the spatial sum.
The relative row admits the source-pinned pointwise estimate or the
summed estimate according to the actual ordered allocation. -/
theorem packet9_rootedFieldParent_le_relativeRows
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent) (k : Fin (r + 2))
    (z : (i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0})
    {κ b t τ κWide c₁ cΓ M : ℝ} (hκ : 0 ≤ κ + τ) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) κWide c₁ cΓ M)
    (hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) :
    let s := infraredScale D.shell j
    let a := d.family
    let α i := (jetKernelOneStepRelativeOccurrence a pivot (fun i => (z i).1) i).1
    let H : Hist j := fun i => X.history i.val
    let L i := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
      (X.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i (fun i => (α i, 0))).1
    let pos := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
      (fun i => (z i).1, x)).val
    let B (i : Fin d.pairs) := Fin.castAdd d.external (Fin.castAdd d.pairs i)
    let W (i : Fin d.pairs) := Fin.castAdd d.external (Fin.natAdd d.pairs i)
    let bi := jetKernelOneStepHistoryBlackEmbedding h.2.val
    let wi := jetKernelOneStepHistoryWhiteEmbedding h.2.val
    let key := jetKernelOneStepParentLineIndex h.1.val h.1.property (owner 0)
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 2)) => e.val.1)
      (fun e : ForestPair (Fin (r + 2)) => e.val.2) h.1.val
    let row v u :=
      let E := jetKernelOneStepParentEndpoints a h (owner 0) pivot (fun i => (z i).1) v u
      ‖sineWickCovariance (X.paired j).value (wickSineAxis L (B (bi (key v))))
        (wickSineAxis L (W (wi (key v)))) E.1 E.2‖ *
        jetKernelOneStepLineWeight ((κ + τ) * Real.sqrt (Real.sqrt 2)) s (E.1.2 - E.2.2)
    let f i := item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (pos (B i)).1
    let g i := item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (pos (W i)).1
    let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := ENNReal.ofReal (b ^ d.external / d.external.factorial *
      t ^ (-engineeringDimension d.external (m + 1)) *
      t ^ jetWordOrder (α ∘ Fin.natAdd (d.pairs + d.pairs)))
    rootedBranchFactor X Y j d pivot ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩ κ b t τ 0 ≤
      ((d.external.factorial : ENNReal)⁻¹ * E * ‖A‖ₑ) *
        ENNReal.ofReal (((cΓ * s) ^ (d.pairs - h.1.val.toList.length) *
          ((∏ i, f (contractionResidualBlack h.2.val i)) *
            ∏ i, g (contractionResidualWhite h.2.val i))) *
          ∏ v, row v (x.val v.val - x.val (renormalizedAnchorParent G
            (wickSpanningTrees_isTree h.1.property).connected (owner 0) v))) := by
  intro s a α H L pos B W bi wi key G row f g A E
  have haxes : D.loc = .sine ∧ 0 < j ∨
      (∀ i : Fin d.pairs, wickSineAxis L (B i) = none) ∧
      (∀ i : Fin d.pairs, wickSineAxis L (W i) = none) :=
    (inheritedComponent_axes_of_selected d pivot owner c z H (X.source j) α hc).imp_right
      fun hn => by
        have hL (i) : L i = none := hn i
        exact ⟨fun i => by simp only [wickSineAxis, hL, Option.bind_none],
          fun i => by simp only [wickSineAxis, hL, Option.bind_none]⟩
  rw [packet9_rootedFieldParent_eq_channel]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  have hrow := Weak51.packet9_centeredChannel_relativeParent_le j hκ hΓ hM hg a h (owner 0)
    pivot (fun i => (z i).1) x (wickSineAxis L ∘ B) (wickSineAxis L ∘ W) haxes
  let C : Matrix (Fin d.pairs) (Fin d.pairs) ℂ := fun i k =>
    sineWickCovariance (X.paired j).value (wickSineAxis L (B i)) (wickSineAxis L (W k))
      (pos (B i)) (pos (W k))
  have hC : item5CenteredCovariance (X.paired j).value L pos = C := rfl
  change ‖renormalizedVertexBBFChannel a (item5CenteredCovariance (X.paired j).value L pos)
    h.1.val h.2.val‖ * _ ≤ _
  rw [hC]
  exact hrow

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
end
