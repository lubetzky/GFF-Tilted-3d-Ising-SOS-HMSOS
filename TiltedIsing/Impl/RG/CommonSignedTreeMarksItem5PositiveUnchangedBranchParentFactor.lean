-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchChannel
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchRequests
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedRequestProduct

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchLabelRestore

/-! # Use the common signed parent factor on untouched rooted columns -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel

open Item5BranchPlacementLabel (rootedEquiv rootedBranchFactor)

variable {D : KernelChart} {r m : ℕ}

/-- The parent factor in the original untouched branch agrees with the
common rooted factor at identical primitive data. The auxiliary child
label preserves the full signed channel before taking its modulus. -/
theorem originalParentFactor_eq_rooted (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt) (κ b t τ : ℝ) :
    let p := (Item5UntouchedBranchLabel.rootedEquiv (u := u) pivot).symm v
    let slot := p.geometry.probeSlot
    let addr := (p.fieldAddress d).2
    let H : Hist j := fun i => X.history i.val
    let l := slot.legs
    let x := slot.positions
    let z := jetKernelOneStepOccurrences addr.2.2.1 l x
    let s := infraredScale D.shell j
    let E := ENNReal.ofReal (b ^ slot.degree / slot.degree.factorial *
      t ^ (-engineeringDimension slot.degree slot.word.length) * t ^ jetWordOrder l)
    let K := ‖addr.wickFactor (D := D) H (X.source j) d.mask (X.paired j).value l x‖ₑ
    let L := ∏ k, ENNReal.ofReal (Real.exp ((κ + τ) * conditionalRGScaledEdgeLength s
      (wickLineSites addr.2.1.2.val (Prod.snd ∘ z) k).1
      (wickLineSites addr.2.1.2.val (Prod.snd ∘ z) k).2))
    (d.external.factorial : ENNReal)⁻¹ * E * (K * L) =
      rootedBranchFactor X X j d pivot v.geometry κ b t τ u := by
  intro p slot addr H l x z s E K L
  let R := (Item5BranchPlacementLabel.rootedEquiv (u := u) pivot).symm v.geometry
  let W (q : Item5RemainderSlot) := ENNReal.ofReal
    (b ^ q.degree / q.degree.factorial *
      t ^ (-engineeringDimension q.degree q.word.length) * t ^ jetWordOrder q.legs)
  have hslot : R.probeSlot = slot :=
    congrArg Item5BranchPlacementLabel.probeSlot (@restoreGeometry r m d pivot v u)
  have hW : W R.probeSlot = E := congrArg W hslot
  have hwick := addr.wickFactor_withChildLabel (D := D) 0 H (X.source j) d.mask (X.paired j).value l x
  have h := congrArg₂ (fun e (w : ℂ) => (d.external.factorial : ENNReal)⁻¹ * e * (‖w‖ₑ * L))
    hW.symm hwick.symm
  exact h

end TiltedIsing.Impl.RG.Packet3.Item5UntouchedRootedLabel
