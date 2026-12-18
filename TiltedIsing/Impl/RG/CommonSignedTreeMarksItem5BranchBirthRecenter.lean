-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRootedCovariance
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredChildExpansion

/-! # The weighted birth factor in rooted branching coordinates -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Both paired tables are recentered on the same rooted placement
before the integrated marked Wick factor is evaluated. This applies
to every original line and residual-entry choice, and retains the
single product of weights on the parent lines. -/
theorem item5PinnedBranchEquiv_symm_weightedCovarianceMark {p : Fin 2 → ℝ × ℝ}
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (anchor : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (g g' : JetKernelOneStepPairingData p)
    (L L' : (i : Fin (r + 1)) → Option (WickSineLeaf a i))
    (κ s : ℝ) (mark : Item5WickMark h) :
    let v := ((item5PinnedBranchEquiv a pivot owner anchor).symm (z, x)).1
    let v₀ := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
      (fun i => (z i).1, x)).val
    let weight (y : Fin (q + q + n) → JetLeg × Pt) :=
      ∏ k, Real.exp (κ * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ y) k).1
        (wickLineSites h.2.val (Prod.snd ∘ y) k).2)
    let birth (y : Fin (q + q + n) → JetLeg × Pt) :=
      ∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        item5WickMarkCovarianceFactor a h u
          (item5CenteredCovariance g.value L y) (item5CenteredCovariance g'.value L' y) mark
    ‖birth v‖ * weight v = ‖birth v₀‖ * weight v₀ := by
  intro v v₀ weight birth
  obtain ⟨hC, hweight⟩ := item5PinnedBranchEquiv_symm_weightedCovariance a h pivot owner anchor z x g L κ s
  have hC' := (item5PinnedBranchEquiv_symm_weightedCovariance a h pivot owner anchor z x g' L' κ s).1
  have hb : birth v = birth v₀ := by
    dsimp only [birth]
    rw [hC, hC']
  exact congrArg₂ (· * ·) (congrArg norm hb) hweight

end TiltedIsing.Impl.RG.Packet3
