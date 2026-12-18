-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildColumns
public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshColorCount

import TiltedIsing.Impl.RG.RouteBFieldGrouped
import TiltedIsing.Impl.RG.RouteBFieldInheritedCover

/-! # The fresh branching mass on the original tested cutoff -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Split the actual fresh branching mass into grouped child columns
and the relative rows of the covariance marks. Both terms keep the
original profile tests, cutoff, and outgoing engineering units. -/
theorem packet9_testedFreshBranchCover_le_childColumns_add_covarianceRows
    {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    (F : Item5Cutoff) {κ b τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let U := X.sourceWickAddresses Y j false
    let R := item5RelativeOccurrenceRow U (D.item5PositiveAddressTransport.wick X Y j false m)
      F (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
    let outside (u : Pt) (a : Σ p : Item5RelativeSourceSlot m, (U (p.atAnchor 0)).Ix) :=
      if X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 = .child then 0
      else R u a * packet9RelativeSourceTest A u a.1
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True) U) A κ b t ≤
      ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ))) *
        ((∑' (v : InheritedGroupedColumn X Y j m pivot) (u : Pt),
          packet9InheritedColumnMassAt X Y j pivot A R v u) + ∑' u, ∑' a, outside u a) := by
  intro s t U R outside
  let W := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  let pull := D.item5PositiveAddressTransport.wick X Y j false m
  let I := Σ p : Item5RelativeSourceSlot m, (U (p.atAnchor 0)).Ix
  let test (u : Pt) (a : I) := packet9RelativeSourceTest A u a.1
  let rows (a : ℝ) := ∑' (u : Pt) (v : I),
    item5RelativeOccurrenceRow U pull F W κ b a t u v * test u v
  let inside (u : Pt) (a : I) :=
    if X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 = .child
    then R u a * test u a else 0
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : t = s / 2 := infraredScale_succ D.shell j
  have hshift : rows t ≤ rows s := by
    exact ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun v =>
      mul_le_mul' (ht.symm ▸ packet9_relativeOccurrenceRow_halve_le U pull F W hκ hb hs u v) le_rfl
  have hsplit : rows s = (∑' u, ∑' a, inside u a) + ∑' u, ∑' a, outside u a := by
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun u => ?_
    change (∑' a : I, R u a * test u a) = (∑' a : I, inside u a) + ∑' a : I, outside u a
    rw [← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    by_cases ha : X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 = .child <;>
      simp only [inside, outside, test, R, W, pull, ha, ite_true, ite_false, add_zero, zero_add]
  have hchild := packet9_testedFreshChildRows_le_grouped X Y j A pivot F κ b τ s t
  refine (packet9_testedPositiveCoverMass_le_relativeOccurrences U pull A F κ b τ
    (ht.symm ▸ half_pos hs) hb).trans ?_
  exact mul_le_mul' le_rfl (hshift.trans (hsplit.trans_le (add_le_add hchild le_rfl)))

end TiltedIsing.Impl.RG.Weak51
end
