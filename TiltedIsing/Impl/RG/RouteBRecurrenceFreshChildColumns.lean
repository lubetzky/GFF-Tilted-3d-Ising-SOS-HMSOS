-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshDivisor
public import TiltedIsing.Impl.RG.RouteBInheritedColumnReindex

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthChildCutoff
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedGroupedCutoff
import TiltedIsing.Impl.RG.RouteBFieldGroupedCount

/-! # Tested child-marked columns at the current primitive switch -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

private theorem tsum_testedFibreCover_le {G C I : Type}
    {p : C → Prop} (E : G ≃ {v : C // p v}) (project : C → I)
    (selected : I → Prop) [DecidablePred selected] (raw test : I → ENNReal) (row : C → ENNReal)
    (hraw : ∀ a, raw a ≤ ∑' v : {v : C // project v = a}, row v.val)
    (hp : ∀ v, selected (project v) → p v) :
    (∑' a, if selected a then raw a * test a else 0) ≤
      ∑' v : G, row (E v).val * test (project (E v).val) := by
  let g (v : C) := row v * test (project v)
  rw [← ENNReal.tsum_fiberwise (fun v : G => g (E v).val) (fun v => project (E v).val)]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : selected a
  · rw [ite_eq_left ha]
    refine (mul_le_mul' (hraw a) le_rfl).trans ?_
    rw [← ENNReal.tsum_mul_right]
    refine le_trans (le_of_eq ?_) (sum_fibre_le_of_subtypeEquiv E project g a
      (fun v hv => hp v (hv ▸ ha)))
    exact tsum_congr fun v => by unfold g; rw [v.property]
  · rw [ite_eq_right ha]
    exact zero_le

private theorem placedChild_testedMass_eq_grouped
    {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    (R : Pt → (Σ a : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j false (a.atAnchor 0)).Ix) → ENNReal)
    (v : InheritedGroupedColumn X Y j m pivot) (u : Pt) :
    let root := (inheritedGroupedEquiv X Y j m pivot v).val
    let a := (Item5RootedCutoffColumn.placedEquiv X Y j m pivot root).original
    R u a * packet9RelativeSourceTest A u a.1 = packet9InheritedColumnMassAt X Y j pivot A R v u := by
  intro root a
  let f (a : Σ z : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j false (z.atAnchor 0)).Ix) :=
    R u a * packet9RelativeSourceTest A u a.1
  delta packet9InheritedColumnMassAt
  exact congrArg f (packet9_original_placedEquiv X Y pivot root)

/-- The child-marked part of the fresh branch admits the actual grouped
column sum. The ordered source test stays fixed on each original fibre. -/
theorem packet9_testedFreshChildRows_le_grouped
    {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    (F : Item5Cutoff) (κ b τ s t : ℝ) :
    let U := X.sourceWickAddresses Y j false
    let R := item5RelativeOccurrenceRow U (D.item5PositiveAddressTransport.wick X Y j false m)
      F (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
    (∑' (u : Pt) (a : Σ p : Item5RelativeSourceSlot m, (U (p.atAnchor 0)).Ix),
      if X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 = .child
      then R u a * packet9RelativeSourceTest A u a.1 else 0) ≤
      ∑' (v : InheritedGroupedColumn X Y j m pivot) (u : Pt),
        packet9InheritedColumnMassAt X Y j pivot A R v u := by
  intro U R
  let G := InheritedGroupedColumn X Y j m pivot
  let E := inheritedGroupedEquiv X Y j m pivot
  let L := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
  let I := Σ p : Item5RelativeSourceSlot m, (U (p.atAnchor 0)).Ix
  let read (v : Item5RootedCutoffColumn X Y j m pivot) : I := (L v).original
  let selected (a : I) := X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 = .child
  let row (u : Pt) (v : Item5RootedCutoffColumn X Y j m pivot) := R u (read v)
  have hraw (u : Pt) (a : I) : R u a ≤
      ∑' v : {v : Item5RootedCutoffColumn X Y j m pivot // read v = a}, row u v.val :=
    Item5RootedCutoffColumn.original_row_le_rooted_fibre X Y j m pivot F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t u a
  have hp (v : Item5RootedCutoffColumn X Y j m pivot) (hv : selected (read v)) : isChildColumn v :=
    (placed_rooted_child_iff v).mp hv
  let source (u : Pt) (a : I) :=
    if selected a then R u a * packet9RelativeSourceTest A u a.1 else 0
  let value (v : G) (u : Pt) :=
    row u (E v).val * packet9RelativeSourceTest A u (read (E v).val).1
  have hsum (u : Pt) : (∑' a : I, source u a) ≤ ∑' v : G, value v u := by
    with_reducible
      exact tsum_testedFibreCover_le E read selected (R u)
        (fun a => packet9RelativeSourceTest A u a.1) (row u) (hraw u) hp
  have hgroup (v : G) (u : Pt) :
      value v u = packet9InheritedColumnMassAt X Y j pivot A R v u := by
    with_reducible exact placedChild_testedMass_eq_grouped X Y j A pivot R v u
  change (∑' u, ∑' a, source u a) ≤ ∑' v, ∑' u, packet9InheritedColumnMassAt X Y j pivot A R v u
  exact (ENNReal.tsum_le_tsum hsum).trans_eq
    (ENNReal.tsum_comm.trans (tsum_congr fun v => tsum_congr (hgroup v)))

end TiltedIsing.Impl.RG.Weak51
end
