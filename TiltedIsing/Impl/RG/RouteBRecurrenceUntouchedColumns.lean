-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBFieldGrouped
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchGrouped

import all TiltedIsing.Impl.RG.RouteBFieldGrouped
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedArity
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedInput

/-! # Test the untouched branch columns before summing the source anchors -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The test on the original cutoff column is the product on the
restored absolute ordered source slots. -/
theorem packet9_relativeSourceTest_untouchedOriginalColumn
    {D : KernelChart} {r m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (d : JetKernelOneStepColorDatum (r + 2)) (pivot : ∀ i, Fin (d.family.words i).length)
    (v : Item5UntouchedRootedLabel d.family m pivot) (u : Pt)
    (w : (((Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v).children X j d).Ix) :
    let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
    packet9RelativeSourceTest A u
      (((Item5UntouchedBranchLabel.rootedEquiv (u := 0) pivot).symm v).originalColumn X j d w).1 =
      ∏ i, ‖A i (p.2.val i)‖ₑ := by
  intro p
  have hs := (item5PinnedBranchEquiv_symm_translate d.family pivot v.2.1
    v.2.2.2.2.1 v.2.2.2.2.2 u).2
  unfold packet9RelativeSourceTest
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  change item5SourceAt
    (anchor (((item5PinnedBranchEquiv d.family pivot v.2.1 0).symm v.2.2.2.2).2.val i) +
      (u - 0))
    (((item5PinnedBranchEquiv d.family pivot v.2.1 0).symm v.2.2.2.2).2.val i).2 =
    p.2.val i
  rw [sub_zero]
  exact (hs i).symm

/-- Read one tested grouped untouched column at its absolute anchor
with the same cutoff and segment weights as the original occurrence. -/
@[expose] noncomputable def packet9UntouchedGroupedColumnMass {D : KernelChart} {m : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    (F : Item5Cutoff) (κ b τ s t : ℝ)
    (v : Σ r : ℕ, Σ owner : Fin (m + 1) → Fin (r + 2), Σ c : Fin (r + 2) → Item5InputComponent,
      Item5UntouchedRootedColumn.FixedAllocationColumn X j (pivot r) owner c) (u : Pt) : ENNReal :=
  let c := Item5UntouchedRootedColumn.groupedEquiv X j m pivot v
  let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  Item5UntouchedRootedColumn.row F W κ b s t u c * packet9RelativeSourceTest A u c.original.1

/-- The entire tested untouched branch is bounded by the grouped
columns on the original cutoff, retaining the test inside each fibre. -/
theorem packet9_testedUntouchedBranchCover_le_grouped
    {D : KernelChart} {m : ℕ} (X : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    (F : Item5Cutoff) {κ b τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let U := X.unchangedWickAddresses j false
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True) U) A κ b t ≤
      ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ))) *
        ∑' v, ∑' u, packet9UntouchedGroupedColumnMass X j A pivot F κ b τ s t v u := by
  intro s t U
  let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  let pull := X.unchangedWickTransport j m
  let rows (a : ℝ) :=
    ∑' (u : Pt) (v : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix),
      item5RelativeOccurrenceRow U pull F W κ b a t u v * packet9RelativeSourceTest A u v.1
  let E := Item5UntouchedRootedColumn.groupedEquiv X j m pivot
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell j
  have hshift : rows t ≤ rows s := by
    exact ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun v =>
      mul_le_mul' (ht.symm ▸ packet9_relativeOccurrenceRow_halve_le U pull F W hκ hb hs u v) le_rfl
  have hrow (u : Pt) :
      (∑' (a : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix),
        item5RelativeOccurrenceRow U pull F W κ b s t u a * packet9RelativeSourceTest A u a.1) ≤
      ∑' v, packet9UntouchedGroupedColumnMass X j A pivot F κ b τ s t v u := by
    let g (v : Item5UntouchedRootedColumn X j m pivot) :=
      Item5UntouchedRootedColumn.row F W κ b s t u v * packet9RelativeSourceTest A u v.original.1
    change _ ≤ ∑' v, g (E v)
    rw [E.tsum_eq g, ← ENNReal.tsum_fiberwise g Item5UntouchedRootedColumn.original]
    refine ENNReal.tsum_le_tsum fun a => ?_
    have h := Item5UntouchedRootedColumn.original_row_le_fibre X j m pivot F W κ b s t u a
    refine (mul_le_mul' h le_rfl).trans_eq ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun v => ?_
    unfold g
    rw [v.property]
  have hsum : rows s ≤ ∑' v, ∑' u, packet9UntouchedGroupedColumnMass X j A pivot F κ b τ s t v u := by
    calc
      _ ≤ ∑' u, ∑' v, packet9UntouchedGroupedColumnMass X j A pivot F κ b τ s t v u :=
        ENNReal.tsum_le_tsum hrow
      _ = _ := ENNReal.tsum_comm
  exact (packet9_testedPositiveCoverMass_le_relativeOccurrences U pull A F κ b τ (ht.symm ▸ half_pos hs) hb).trans
    (mul_le_mul' le_rfl (hshift.trans hsum))

end TiltedIsing.Impl.RG.Weak51
end
