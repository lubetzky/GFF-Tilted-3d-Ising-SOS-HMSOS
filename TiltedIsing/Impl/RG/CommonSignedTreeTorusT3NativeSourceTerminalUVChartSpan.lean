-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWeight
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleLength
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVRootSupport
import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import TiltedIsing.Impl.RG.DiracParityShellMoments
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeSlots

/-! # Spatial price on the original shell-zero supports -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The source and emitter positions of an incident word are covered
by the original UV input supports. Their diameter costs the primitive
diameters and the selected lines of the original BBF history. -/
theorem UVNativeTupleHistory.sourcedDiameterWeight_le
    {T : RGTorusShape} {E : Finset CoefficientRgEdge} {k m : ℕ}
    (e : Fin (m+1) → E) (owner : Fin (m+1) → Fin (k+1))
    {P : Fin (k+1) → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))}
    (hin : VacuumTorusAllocationIncident e owner P) (h : UVNativeTupleHistory P)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let mode := torusFirstStepModeQuotientEquiv T
    let src j := mode (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val)).1.val.1
    let emit i := mode (h.emitter i).2.1
    letI := finiteVolumeJetPseudoMetric Γ[T]
    let cluster i := (fun q : QuotientHexVertex (rgPeriodLattice T.basis) => mode q.1) ''
      (torusFirstTreesInputSupport (P i) : Set _)
    Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src emit))) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (cluster i)))) *
        h.selectedReserve (κ * Real.sqrt s) := by
  intro mode src emit cluster
  letI := finiteVolumeJetPseudoMetric Γ[T]
  let root := owner 0
  let S := h.2.1
  let graph := forestEdgeSetGraph (fun e : ForestPair (Fin (k+1)) => e.1.1) (fun e => e.1.2) S.val
  let hc : graph.Connected := (wickSpanningTrees_isTree S.property).connected
  let parentLine := jetKernelOneStepParentLineIndex S.val S.property root
  let word := physicalTorusOuterWords P
  let label := firstTreeInputSlotLabel word
  let family := firstTreeInputWordFamily word
  let role := firstTreeChoiceRole (fun t => (label t).2 != 0) h.1.val
  let B := firstTreeRoleBlackSlot role h.1.property
  let W := firstTreeRoleWhiteSlot role h.1.property
  let b j := B (jetKernelOneStepHistoryBlackEmbedding h.2.2.val j)
  let w j := W (jetKernelOneStepHistoryWhiteEmbedding h.2.2.val j)
  let site t := rgBerezinCoordinateIndex T (label t).1
  have hmem t : mode (site t) ∈ cluster (family.owner t) := by
    refine ⟨(site t, decide ((label t).2 = 0)), ?_, rfl⟩
    exact (vacuumTorus_nativeSlot_injective_and_mem P).2 t
  have hend (v : {i // i ≠ root}) :
      s(family.owner (b (parentLine v)), family.owner (w (parentLine v))) =
        s(v.val, renormalizedAnchorParent graph hc root v) := by
    have hh := jetKernelOneStep_parent_line_endpoints S.val S.property root
      (family.owner ∘ B) (family.owner ∘ W) h.2.2 v
    exact hh
  let pa (v : {i // i ≠ root}) := if family.owner (b (parentLine v)) = v.val
    then mode (site (w (parentLine v))) else mode (site (b (parentLine v)))
  let ch (v : {i // i ≠ root}) := if family.owner (b (parentLine v)) = v.val
    then mode (site (b (parentLine v))) else mode (site (w (parentLine v)))
  have hends (v : {i // i ≠ root}) :
      pa v ∈ cluster (renormalizedAnchorParent graph hc root v) ∧ ch v ∈ cluster v.val := by
    rcases Sym2.eq_iff.mp (hend v) with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · simp only [pa, ch, if_pos hb]
      exact ⟨hw ▸ hmem (w (parentLine v)), hb ▸ hmem (b (parentLine v))⟩
    · have hne : family.owner (b (parentLine v)) ≠ v.val :=
        hb.trans_ne (renormalizedAnchorParent_adj graph hc root v).ne.symm
      simp only [pa, ch, if_neg hne]
      exact ⟨hb ▸ hmem (b (parentLine v)), hw ▸ hmem (w (parentLine v))⟩
  have hsub : Set.range (Sum.elim src emit) ⊆ ⋃ i, cluster i := by
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl j =>
      refine Set.mem_iUnion.mpr ⟨owner j, _, ?_, rfl⟩
      exact torusFirstTreesInputSupport_mem_of_sourceOrbit _ _ (hin.1 j)
    | inr i =>
      exact Set.mem_iUnion.mpr ⟨(h.emitter i).1, (h.emitter i).2, h.emitter_mem i, rfl⟩
  have hfinite (i : Fin (k+1)) : (cluster i).Finite := (Finset.finite_toSet _).image _
  rw [quotientTupleDiameter_eq_diam]
  have hmono := Metric.diam_mono hsub (Set.finite_iUnion hfinite).isBounded
  apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hmono hs)) hκ)).trans
  refine (jetKernelOneStep_weight_connected_tree graph hc root cluster pa ch
    (fun v => (hends v).1) (fun v => (hends v).2) κ s hκ hs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  let gap j := dist (mode (site (b j))) (mode (site (w j)))
  have hd (v : {i // i ≠ root}) : dist (pa v) (ch v) = gap (parentLine v) := by
    dsimp only [pa, ch, gap]
    split_ifs
    · exact dist_comm _ _
    · rfl
  simp_rw [hd]
  rw [Equiv.prod_comp parentLine (fun j => Real.exp (κ * Real.sqrt (s * gap j)))]
  change (∏ j, Real.exp (κ * Real.sqrt (s * gap j))) ≤
    ∏ j, firstIntegrationSpatialWeight (κ * Real.sqrt s) (h.selectedDisplacement j)
  apply Finset.prod_le_prod₀ (fun _ _ => Real.exp_nonneg _)
  intro j _
  have hgap : gap j ≤ momentumNorm (rgIntegerDisplacement (h.selectedDisplacement j)) := by
    let z := torusFirstStepModeCoordinates (site (b j)).out -
      torusFirstStepModeCoordinates (site (w j)).out
    have hz : (h.selectedDisplacement j : Q[T]) = mode (site (b j)) - mode (site (w j)) := by
      change (QuotientAddGroup.mk' Γ[T]) (z + (vacuumTreeShortestShift Γ[T] z).val) = _
      have hzero : (QuotientAddGroup.mk' Γ[T]) (vacuumTreeShortestShift Γ[T] z).val = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr (vacuumTreeShortestShift Γ[T] z).property
      rw [map_add, hzero, add_zero]
      change (QuotientAddGroup.mk' Γ[T]) (torusFirstStepModeCoordinates (site (b j)).out -
        torusFirstStepModeCoordinates (site (w j)).out) = _
      rw [map_sub]
      change ((torusFirstStepModeCoordinates (site (b j)).out : Q[T]) -
        (torusFirstStepModeCoordinates (site (w j)).out : Q[T])) = _
      rw [← torusFirstStepModeQuotientEquiv_mk, ← torusFirstStepModeQuotientEquiv_mk]
      have hout (q : HexCoord ⧸ rgPeriodLattice T.basis) :
          (q.out : HexCoord ⧸ rgPeriodLattice T.basis) = q := Quotient.out_eq q
      rw [hout, hout]
    change finiteVolumeJetDistance Γ[T] (mode (site (b j)) - mode (site (w j))) ≤ _
    rw [← hz]
    exact (finiteVolumeJetDistance_le_lift Γ[T] _).trans (diracLatticeNorm_le_momentumNorm _)
  unfold firstIntegrationSpatialWeight
  rw [mul_assoc, ← Real.sqrt_mul hs]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hgap hs)) hκ)

end TiltedIsing.Impl.RG.Packet3
