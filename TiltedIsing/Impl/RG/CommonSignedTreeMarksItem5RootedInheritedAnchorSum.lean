-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedNormalizedAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedChannelSum

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedSourceChannel
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchChannel
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestProduct

/-! # Sum the parent factor of the original inherited cutoff over relative anchors -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- The incoming allocations and the full ordered relative field labels
stay fixed while the parent factor is summed over the child anchors. The
first source's child provides the root. Each of the other child pivots is
summed by a selected Wick line. The exterior and allocation factorials
are in the original units. -/
theorem rootedBranchFactor_tsum_le_of_inherited
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent) (k : Fin (r + 2))
    (z : (i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    {κ τ b t c₁ cΓ M : ℝ} (hκ : 0 ≤ κ + τ) (hΓc : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M) :
    let s := infraredScale D.shell j
    let P := {x : Fin (r + 2) → Pt // x (owner 0) = 0}
    let y := fun i => (z i).1
    let a := d.family
    let α i := (jetKernelOneStepRelativeOccurrence a pivot y i).1
    let H : Hist j := fun i => X.history i.val
    let L i := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
      (X.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i (fun i => (α i, 0))).1
    let B : Fin d.pairs → Fin (d.pairs + d.pairs + d.external) :=
      fun i => Fin.castAdd d.external (Fin.castAdd d.pairs i)
    let W : Fin d.pairs → Fin (d.pairs + d.pairs + d.external) :=
      fun i => Fin.castAdd d.external (Fin.natAdd d.pairs i)
    let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := ENNReal.ofReal (b ^ d.external / d.external.factorial *
      t ^ (-engineeringDimension d.external (m + 1)) *
      t ^ jetWordOrder (α ∘ Fin.natAdd (d.pairs + d.pairs)))
    (D.loc = .sine ∧ 0 < j ∨ ∀ i, L i = none) →
    (∑' x : P, rootedBranchFactor X Y j d pivot ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩ κ b t τ 0) ≤
      (d.external.factorial : ENNReal)⁻¹ * E * ‖A‖ₑ *
        ENNReal.ofReal ((cΓ * s) ^ (d.pairs - (r + 1)) * (c₁ / s) ^ (r + 1) *
          ((∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (B i)) (α (B i))) *
            ∏ i, item5CenteredLegCost (M * s) s (wickSineAxis L (W i)) (α (W i)))) := by
  intro s P y a α H L B W A E haxes
  let g := X.paired j
  let p₀ (x : P) := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
    (y, x)).val
  let C (x : P) := item5CenteredCovariance g.value L (p₀ x)
  let weight (w : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) :=
    ∏ i, Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ w) i).1
      (wickLineSites h.2.val (Prod.snd ∘ w) i).2)
  let row (x : P) := ‖renormalizedVertexBBFChannel a (C x) h.1.val h.2.val‖ * weight (p₀ x)
  have hlabels (x : P) : Prod.fst ∘ p₀ x = α := by
    funext i
    change (p₀ x i).1 = α i
    have hx := congrArg (fun p : JetLeg × Pt => p.1)
      (jetKernelOneStepSpatialEquiv_symm_occurrence a (owner 0) pivot y x i)
    exact hx
  have hC (x : P) : C x = fun i u =>
      sineWickCovariance g.value (wickSineAxis L (B i)) (wickSineAxis L (W u))
        (α (B i), (p₀ x (B i)).2) (α (W u), (p₀ x (W u)).2) := by
    funext i u
    have hl (v : Fin (d.pairs + d.pairs + d.external)) := congrFun (hlabels x) v
    change sineWickCovariance g.value (wickSineAxis L (B i)) (wickSineAxis L (W u))
      (p₀ x (B i)) (p₀ x (W u)) = _
    rw [← hl (B i), ← hl (W u)]
    rfl
  have haxes' : D.loc = .sine ∧ 0 < j ∨
      (∀ i : Fin d.pairs, wickSineAxis L (B i) = none) ∧
      (∀ i : Fin d.pairs, wickSineAxis L (W i) = none) := by
    refine haxes.imp_right fun hn => ⟨fun i => ?_, fun i => ?_⟩
    all_goals simp only [wickSineAxis, hn, Option.bind_none]
  have hsum := item5_rootedCenteredChannel_sum_le_of_shell j g hκ hΓc hM hg a h
    (owner 0) pivot y (wickSineAxis L ∘ B) (wickSineAxis L ∘ W) (α ∘ B) (α ∘ W) haxes'
  let rawRow (x : P) := ‖renormalizedVertexBBFChannel a
    (fun i u => sineWickCovariance g.value (wickSineAxis L (B i)) (wickSineAxis L (W u))
      (α (B i), (p₀ x (B i)).2) (α (W u), (p₀ x (W u)).2)) h.1.val h.2.val‖ * weight (p₀ x)
  change Summable rawRow ∧ (∑' x, rawRow x) ≤ _ at hsum
  have hraw : rawRow = row := by
    funext x
    exact congrArg (fun M => ‖renormalizedVertexBBFChannel a M h.1.val h.2.val‖ * weight (p₀ x))
      (hC x).symm
  rw [hraw] at hsum
  have hpoint (x : P) :
      rootedBranchFactor X Y j d pivot ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩ κ b t τ 0 =
        ((d.external.factorial : ENNReal)⁻¹ * E * ‖A‖ₑ) * ENNReal.ofReal (row x) := by
    let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inl k⟩, z, x⟩
    let p := (item5PinnedBranchEquiv a pivot owner 0).symm (z, x)
    let addr := item5BranchAddressAt owner p h c (.inl k)
    let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let f := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
    let H' : Hist j := fun i => Y.history i.val
    let raw := addr.wickFactor (D := D) H H' (X.source j) (Y.source j) d.mask
      g.value (Y.paired j).value l f
    let raw' := addr.wickFactor (D := D) H H (X.source j) (X.source j) d.mask
      g.value g.value l f
    have hh : raw = raw' :=
      (Item5CenteredAddress.wickFactor_inherited_eq_channel (D := D) addr H H' (X.source j) (Y.source j) d.mask
        g.value (Y.paired j).value l f k rfl).trans
      (Item5CenteredAddress.wickFactor_inherited_eq_channel (D := D) addr H H (X.source j) (X.source j) d.mask
        g.value g.value l f k rfl).symm
    let L₀ (i : Fin (r + 2)) := (item5CenteredChild a d.mask
        ((Item5CenteredState.localState D).component H (X.source j)
          ((item5AllocationSlots owner i).map (z i).2) (c i)) i (p₀ x)).1
    have hL : L₀ = L := funext fun i =>
      item5_centeredChild_orientation_of_labels_eq a d.mask _ i _ _ (hlabels x)
    have hnorm : ‖raw'‖ * weight p.1 = ‖A‖ *
        (‖renormalizedVertexBBFChannel a (item5CenteredCovariance g.value L₀ (p₀ x))
          h.1.val h.2.val‖ * weight (p₀ x)) :=
      item5_rootedBranch_norm_inheritedWickFactor_mul_weight_eq (D := D)
        pivot owner 0 z x h c k H (X.source j) d.mask g (κ + τ) s
    have hw : ‖raw‖ * weight p.1 = ‖A‖ * row x := by
      rw [hh]
      rw [hL] at hnorm
      exact hnorm
    have hfield : jetKernelOneStepOccurrences addr.2.2.1 l f = p.1 :=
      @placement_fields d.pairs d.external m 0 p
    have hl : l = α ∘ Fin.natAdd (d.pairs + d.pairs) := by
      have hp : Prod.fst ∘ p.1 = Prod.fst ∘ p₀ x := by
        have he := congrArg (Prod.fst ∘ ·) (item5PinnedBranchEquiv_symm_fields a pivot owner 0 z x)
        exact he
      exact congrArg (· ∘ Fin.natAdd (d.pairs + d.pairs)) (hp.trans (hlabels x))
    have he :
        let slot := ((rootedEquiv (u := 0) pivot).symm v).probeSlot
        ENNReal.ofReal (b ^ slot.degree / slot.degree.factorial *
          t ^ (-engineeringDimension slot.degree slot.word.length) * t ^ jetWordOrder slot.legs) = E := by
      dsimp only
      rw [rooted_probeSlot_eq d pivot v 0]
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
  simp_rw [hpoint, ENNReal.tsum_mul_left]
  apply mul_le_mul_right
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := row)
    (fun x => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)) hsum.1]
  exact ENNReal.ofReal_le_ofReal hsum.2

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
