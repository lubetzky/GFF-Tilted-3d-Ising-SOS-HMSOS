-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestProduct

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthFactor
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredFibreIdentity
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestFactor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestProduct

/-! # The signed covariance birth factor of the original rooted column -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

/-- On a covariance birth column, the parent factor is the integrated
signed mark on the field-pinned placement. The exterior jet weight and
the full ordered-allocation normalization are preserved. -/
theorem rootedBranchFactor_eq_integratedCovariance
    {D : KernelChart} {r m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (π : Equiv.Perm (Fin d.external)) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (c : Fin (r + 2) → Item5InputComponent)
    (mark : Fin h.1.val.toList.length ⊕
      (Fin (d.pairs - h.1.val.toList.length) × Fin (d.pairs - h.1.val.toList.length)))
    (z : (i : Fin (r + 2)) → Item5ChildAllocation (L := JetLeg) d.family pivot owner i)
    (x : {x : Fin (r + 2) → Pt // x (owner 0) = 0}) (κ τ b t : ℝ) (u : Pt) :
    let s := infraredScale D.shell j
    let a := d.family
    let y := fun i => (z i).1
    let α i := (jetKernelOneStepRelativeOccurrence a pivot y i).1
    let p₀ := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
      (y, x)).val
    let H : Hist j := fun i => X.history i.val
    let L i := (item5CenteredChild a d.mask ((Item5CenteredState.localState D).component H
      (X.source j) ((item5AllocationSlots owner i).map (z i).2) (c i)) i (fun i => (α i, 0))).1
    let A : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization a *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := ENNReal.ofReal (b ^ d.external / d.external.factorial *
      t ^ (-engineeringDimension d.external (m + 1)) *
      t ^ jetWordOrder (α ∘ Fin.natAdd (d.pairs + d.pairs)))
    let birth := ∫ v in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h v (item5CenteredCovariance (X.paired j).value L p₀)
        (item5CenteredCovariance (Y.paired j).value L p₀) (.inr mark)
    let weight := ∏ i, Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ p₀) i).1 (wickLineSites h.2.val (Prod.snd ∘ p₀) i).2)
    rootedBranchFactor X Y j d pivot ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩ κ b t τ u =
      ((d.external.factorial : ENNReal)⁻¹ * E * ‖A‖ₑ) * ENNReal.ofReal (‖birth‖ * weight) := by
  intro s a y α p₀ H L A E birth weight
  let v : Item5BranchRootedLabel a m pivot := ⟨π, owner, h, ⟨c, .inr mark⟩, z, x⟩
  let p := (item5PinnedBranchEquiv a pivot owner u).symm (z, x)
  let addr := item5BranchAddressAt owner p h c (.inr mark)
  let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let f := Prod.snd ∘ p.1 ∘ Fin.natAdd (d.pairs + d.pairs)
  let K : Hist j := fun i => Y.history i.val
  let raw := addr.wickFactor (D := D) H K (X.source j) (Y.source j) d.mask
    (X.paired j).value (Y.paired j).value l f
  let W (w : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) i :=
    Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites h.2.val (Prod.snd ∘ w) i).1 (wickLineSites h.2.val (Prod.snd ∘ w) i).2)
  have hlabel : Prod.fst ∘ p₀ = α := by
    funext i
    change (p₀ i).1 = α i
    have he := congrArg (fun p : JetLeg × Pt => p.1)
      (jetKernelOneStepSpatialEquiv_symm_occurrence a (owner 0) pivot y x i)
    exact he
  let L₀ (i : Fin (r + 2)) := (item5CenteredChild a d.mask
    ((Item5CenteredState.localState D).component H (X.source j)
      ((item5AllocationSlots owner i).map (z i).2) (c i)) i p₀).1
  have hL : L₀ = L := funext fun i =>
    item5_centeredChild_orientation_of_labels_eq a d.mask _ i _ _ hlabel
  have hnorm := item5_rootedBranch_norm_wickFactor_mul_weight_eq (D := D)
    pivot owner u z x h c (.inr mark) H K (X.source j) (Y.source j) d.mask
    (X.paired j) (Y.paired j) (κ + τ) s
  change ‖raw‖ * (∏ i, W p.1 i) = ‖A‖ *
    (‖∫ v in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      item5WickMarkCovarianceFactor a h v (item5CenteredCovariance (X.paired j).value L₀ p₀)
        (item5CenteredCovariance (Y.paired j).value L₀ p₀) (.inr mark)‖ * weight) at hnorm
  rw [hL] at hnorm
  have hfield : jetKernelOneStepOccurrences addr.2.2.1 l f = p.1 :=
    @placement_fields d.pairs d.external m u p
  have hl : l = α ∘ Fin.natAdd (d.pairs + d.pairs) := by
    have hp : Prod.fst ∘ p.1 = Prod.fst ∘ p₀ := by
      have he := congrArg (Prod.fst ∘ ·) (item5PinnedBranchEquiv_symm_fields a pivot owner u z x)
      exact he
    exact congrArg (· ∘ Fin.natAdd (d.pairs + d.pairs)) (hp.trans hlabel)
  have he :
      let slot := ((rootedEquiv (u := u) pivot).symm v).probeSlot
      ENNReal.ofReal (b ^ slot.degree / slot.degree.factorial *
        t ^ (-engineeringDimension slot.degree slot.word.length) * t ^ jetWordOrder slot.legs) = E := by
    dsimp only
    rw [rooted_probeSlot_eq d pivot v u]
    change ENNReal.ofReal (b ^ d.external / d.external.factorial *
      t ^ (-engineeringDimension d.external (List.ofFn p.2.val).length) * t ^ jetWordOrder l) = E
    rw [List.length_ofFn, hl]
  unfold rootedBranchFactor
  change (d.external.factorial : ENNReal)⁻¹ * _ *
    (‖raw‖ₑ * (∏ i, ENNReal.ofReal
      (W (jetKernelOneStepOccurrences addr.2.2.1 l f) i))) = _
  rw [he]
  have hW := congrArg (fun sites => ∏ i, ENNReal.ofReal (W sites i)) hfield
  calc
    _ = (d.external.factorial : ENNReal)⁻¹ * E *
        (‖raw‖ₑ * (∏ i, ENNReal.ofReal (W p.1 i))) :=
      congrArg (fun c => (d.external.factorial : ENNReal)⁻¹ * E * (‖raw‖ₑ * c)) hW
    _ = _ := by
      rw [enorm_mul_lineProd _ _ (fun _ => Real.exp_nonneg _), hnorm,
        ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ← mul_assoc]

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
