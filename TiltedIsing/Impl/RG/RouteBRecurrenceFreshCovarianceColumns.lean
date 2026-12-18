-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildFee
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceGroupedEquiv

import all TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildColumns
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff

/-! # Original cutoffs and profile tests on the covariance columns -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Keeping the tests on the same restored source tuple, route every
fresh covariance row to the grouped line and residual-entry columns.
Both mark kinds retain their dependent indices and original cutoff. -/
theorem packet9_testedFreshCovarianceRows_le_grouped
    {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    (F : Item5Cutoff) (κ b τ s t : ℝ) :
    let W := X.sourceWickAddresses Y j false
    let R := item5RelativeOccurrenceRow W (D.item5PositiveAddressTransport.wick X Y j false m)
      F (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
    let E := covarianceGroupedEquiv X Y j m pivot
    let L := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
    (∑' (u : Pt) (a : Σ p : Item5RelativeSourceSlot m, (W (p.atAnchor 0)).Ix),
      if X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 = .child
      then 0 else R u a * packet9RelativeSourceTest A u a.1) ≤
      ∑' (v : CovarianceGroupedColumn X Y j m pivot) (u : Pt),
        let a := (L (E v).val).original
        R u a * packet9RelativeSourceTest A u a.1 := by
  intro W R E L
  let G := CovarianceGroupedColumn X Y j m pivot
  let I := Σ p : Item5RelativeSourceSlot m, (W (p.atAnchor 0)).Ix
  let read (v : Item5RootedCutoffColumn X Y j m pivot) : I := (L v).original
  let selected (a : I) := X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 ≠ .child
  let row (u : Pt) (v : Item5RootedCutoffColumn X Y j m pivot) := R u (read v)
  have hraw (u : Pt) (a : I) : R u a ≤
      ∑' v : {v : Item5RootedCutoffColumn X Y j m pivot // read v = a}, row u v.val :=
    Item5RootedCutoffColumn.original_row_le_rooted_fibre X Y j m pivot F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t u a
  have hp (v : Item5RootedCutoffColumn X Y j m pivot) (hv : selected (read v)) : ¬isChildColumn v :=
    fun hc => hv ((placed_rooted_child_iff v).mpr hc)
  let source (u : Pt) (a : I) :=
    if selected a then R u a * packet9RelativeSourceTest A u a.1 else 0
  let value (v : G) (u : Pt) :=
    row u (E v).val * packet9RelativeSourceTest A u (read (E v).val).1
  have hsum (u : Pt) : (∑' a : I, source u a) ≤ ∑' v : G, value v u := by
    with_reducible
      exact tsum_testedFibreCover_le E read selected (R u)
        (fun a => packet9RelativeSourceTest A u a.1) (row u) (hraw u) hp
  have hsource (u : Pt) (a : I) :
      (if X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 = .child then 0
        else R u a * packet9RelativeSourceTest A u a.1) = source u a := by
    by_cases h : X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 = .child <;>
      simp [source, selected, h]
  simp only [hsource]
  exact (ENNReal.tsum_le_tsum hsum).trans_eq ENNReal.tsum_comm

end TiltedIsing.Impl.RG.Weak51
end
