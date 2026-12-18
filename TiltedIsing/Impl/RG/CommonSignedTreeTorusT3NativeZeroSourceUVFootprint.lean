-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedLift
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPath
import Mathlib.Tactic

/-! # Geometry of the discarded source-free ultraviolet lifts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer

/-- The complete footprint of a lifted source-free history embeds if
the actual selected lines and internal endpoint trees have total length
below the shortest period. A nonembedded lift must spend at least
one full period in those lengths. -/
theorem physicalT3_nativeUVFootprint_diameter_and_injOn
    {k : ℕ} (T : RGTorusShape)
    (p : Fin (k+1) → FirstTreeCanonicalInput) (Z : Fin (k+1) → HexCoord)
    (tree : Finset (ForestPair (Fin (k+1)))) (htree : tree ∈ wickSpanningTrees)
    {q : ℕ} (b w : Fin q → Fin (k+1)) (history : ContractionHistory q tree.toList.length)
    (hc : ContractionHistoryCompatible tree.toList b w history)
    (root : Fin (k+1)) (x y : Fin q → HexVertex)
    (hx : ∀ a, x a ∈ rgPlanarPatternSupportFinset (p (b a)).1)
    (hy : ∀ d, y d ∈ rgPlanarPatternSupportFinset (p (w d)).1) :
    let B a := jetShellSite ((x a).1 + Z (b a))
    let W d := jetShellSite ((y d).1 + Z (w d))
    let len := (∑ v, vacuumInputConnectingLength (.inl (p v).1)) +
      ∑ l : Fin tree.toList.length,
        dist (B (jetKernelOneStepHistoryBlackEmbedding history l))
          (W (jetKernelOneStepHistoryWhiteEmbedding history l))
    let footprint := witnessFirstStepPlanarVacuumCells ⟨k, fun v => firstBulkInputTranslation (Z v) (p v)⟩
    (∀ a ∈ footprint, ∀ d ∈ footprint, momentumNorm (rgIntegerDisplacement (a - d)) ≤ len) ∧
      (len < vacuumTreeSystole T →
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (footprint : Set HexCoord)) := by
  intro B W len footprint
  let Y (v : Fin (k+1)) := Set.range fun z : ↥(rgPlanarPatternSupportFinset (p v).1 : Set HexVertex) =>
    jetShellSite (z.val.1 + Z v)
  let bb (l : Fin tree.toList.length) := jetKernelOneStepHistoryBlackEmbedding history l
  let ww (l : Fin tree.toList.length) := jetKernelOneStepHistoryWhiteEmbedding history l
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (k+1)) => e.1.1) (fun e => e.1.2) tree
  let hG := (wickSpanningTrees_isTree htree).connected
  let A := {v : Fin (k+1) // v ≠ root}
  let line := jetKernelOneStepParentLineIndex tree htree root
  let L (v : A) := if b (bb (line v)) = v.val then W (ww (line v)) else B (bb (line v))
  let U (v : A) := if b (bb (line v)) = v.val then B (bb (line v)) else W (ww (line v))
  have hB (a : Fin q) : B a ∈ Y (b a) := ⟨⟨x a, hx a⟩, rfl⟩
  have hW (d : Fin q) : W d ∈ Y (w d) := ⟨⟨y d, hy d⟩, rfl⟩
  have hends (v : A) :
      (b (bb (line v)) = v.val ∧ w (ww (line v)) = renormalizedAnchorParent G hG root v) ∨
      (b (bb (line v)) = renormalizedAnchorParent G hG root v ∧ w (ww (line v)) = v.val) :=
    Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints tree htree root b w
      ⟨history, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩ v)
  have hLU (v : A) : L v ∈ Y (renormalizedAnchorParent G hG root v) ∧ U v ∈ Y v.val := by
    rcases hends v with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · simpa only [L, U, ite_eq_left hb, hb, hw] using And.intro (hW (ww (line v))) (hB (bb (line v)))
    · have hn : b (bb (line v)) ≠ v.val := hb ▸ (renormalizedAnchorParent_adj G hG root v).ne.symm
      simpa only [L, U, ite_eq_right hn, hb, hw] using And.intro (hB (bb (line v))) (hW (ww (line v)))
  have hdist (v : A) : dist (L v) (U v) = dist (B (bb (line v))) (W (ww (line v))) := by
    unfold L U
    split_ifs
    · exact dist_comm _ _
    · rfl
  have hY (v : Fin (k+1)) : Metric.diam (Y v) ≤ vacuumInputConnectingLength (.inl (p v).1) := by
    apply Metric.diam_le_of_forall_dist_le (vacuumInputConnectingLength_nonneg _)
    rintro _ ⟨a,rfl⟩ _ ⟨d,rfl⟩
    have h := vacuumInputConnectingLength_dist_le (.inl (p v).1) a d
    rw [vacuumTree_distance_eq] at h ⊢
    rwa [add_sub_add_right_eq_sub]
  have h := vacuumTreeCluster_diam_le G hG root Y L U (fun v => (hLU v).1) (fun v => (hLU v).2)
  simp_rw [hdist] at h
  rw [line.sum_comp (fun l => dist (B (bb l)) (W (ww l)))] at h
  have hdiam : Metric.diam (⋃ v, Y v) ≤ len :=
    h.trans (add_le_add_left (Finset.sum_le_sum fun v _ => hY v) _)
  have hmem (a : HexCoord) (ha : a ∈ footprint) : jetShellSite a ∈ ⋃ v, Y v := by
    rw [show footprint = _ from lastMode_movingVacuumCells_independentTranslation p Z] at ha
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    exact Set.mem_iUnion.mpr ⟨v, ⟨⟨z, hz⟩, rfl⟩⟩
  have hBounded : Bornology.IsBounded (⋃ v, Y v) :=
    (Set.finite_iUnion (fun _ => Set.finite_range _)).isBounded
  have hDist (a : HexCoord) (ha : a ∈ footprint) (d : HexCoord) (hd : d ∈ footprint) :
      momentumNorm (rgIntegerDisplacement (a - d)) ≤ len := by
    have h := (Metric.dist_le_diam_of_mem hBounded (hmem a ha) (hmem d hd)).trans hdiam
    rwa [vacuumTree_distance_eq] at h
  refine ⟨hDist, ?_⟩
  intro hLen a ha d hd he
  by_contra hne
  let t : rgPeriodLattice T.basis := ⟨a - d, QuotientAddGroup.eq_iff_sub_mem.mp he⟩
  have ht : t ≠ 0 := fun ht => hne (sub_eq_zero.mp (congrArg Subtype.val ht))
  have hperiod := (vacuumTreeSystole_spec T).2 t ht
  exact (not_lt_of_ge (hperiod.trans (hDist a ha d hd))) hLen

end TiltedIsing.Impl.RG.Packet3
