-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveData
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveCoordinates

/-! # Connecting weights for the sources of a selected Wick history -/

public section

namespace TiltedIsing.Impl.RG

open Classical

/-- The outgoing spatial weight may include every point in the child
sets. In particular both retained fermion positions and source marks
can appear in the outgoing diameter, paid by the same selected Wick
lines (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem jetKernelOneStep_childUnionWeight_le_of_childMarks
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    (X : Fin (r + 1) → Set (ℝ × ℝ))
    (hfields : ∀ j, rgIntegerDisplacement (z j) ∈ X (a.owner j))
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
        ∏ k : Fin h.1.val.toList.length,
          jetKernelOneStepLineWeight κ s
            (z (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val k))) -
            z (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))) := by
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let hc := (wickSpanningTrees_isTree h.1.property).connected
  let I := {v : Fin (r + 1) // v ≠ root}
  let b (i : I) := jetKernelOneStepParentBlackSlot a h root i
  let w (i : I) := jetKernelOneStepParentWhiteSlot a h root i
  let A (i : I) := if a.owner (b i) = i.val then
    rgIntegerDisplacement (z (w i)) else rgIntegerDisplacement (z (b i))
  let B (i : I) := if a.owner (b i) = i.val then
    rgIntegerDisplacement (z (b i)) else rgIntegerDisplacement (z (w i))
  have hm (i : I) : A i ∈ X (renormalizedAnchorParent G hc root i) ∧ B i ∈ X i.val := by
    rcases jetKernelOneStep_parent_slot_owners a h root i with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · simp only [A, B, b, w, ite_eq_left hb]
      exact ⟨hw ▸ hfields _, hb ▸ hfields _⟩
    · have hne : a.owner (b i) ≠ i.val := hb.trans_ne
        (renormalizedAnchorParent_adj G hc root i).ne.symm
      simp only [A, B, b, w, ite_eq_right hne]
      exact ⟨hb ▸ hfields _, hw ▸ hfields _⟩
  have hdist (x y : ℤ × ℤ) : dist (rgIntegerDisplacement x) (rgIntegerDisplacement y) =
      ‖rgIntegerDisplacement (x - y)‖ := by
    rw [dist_eq_norm]
    congr 1
    ext <;> simp [rgIntegerDisplacement]
  refine (jetKernelOneStep_weight_connected_tree G hc root X A B
    (fun i => (hm i).1) (fun i => (hm i).2) κ s hκ hs).trans_eq ?_
  congr 1
  let k := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  let line (i : Fin h.1.val.toList.length) :=
    jetKernelOneStepLineWeight κ s
      (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val i))) -
        z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val i))))
  rw [← Equiv.prod_comp k line]
  apply Finset.prod_congr rfl
  intro i _
  change Real.exp (κ * Real.sqrt (s * dist (A i) (B i))) =
    jetKernelOneStepLineWeight κ s (z (b i) - z (w i))
  unfold A B jetKernelOneStepLineWeight
  split_ifs
  · rw [dist_comm, hdist]
  · rw [hdist]

/-- At a merger, the diameter weight for two fixed sources is paid by
the complete child weights and the actual selected Wick lines. Each
child set contains its field coordinates and may also contain its
source marks. No line through a source is assumed to have that source
as a fermion endpoint (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem jetKernelOneStep_sourceDistance_le_of_childMarks
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    (X : Fin (r + 1) → Set (ℝ × ℝ)) (hX : ∀ i, (X i).Finite)
    (hfields : ∀ j, rgIntegerDisplacement (z j) ∈ X (a.owner j))
    (u v : ℤ × ℤ) (hu : rgIntegerDisplacement u ∈ ⋃ i, X i)
    (hv : rgIntegerDisplacement v ∈ ⋃ i, X i)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    jetKernelOneStepLineWeight κ s (u - v) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
        ∏ k : Fin h.1.val.toList.length,
          jetKernelOneStepLineWeight κ s
            (z (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val k))) -
            z (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))) := by
  have hdist (x y : ℤ × ℤ) : dist (rgIntegerDisplacement x) (rgIntegerDisplacement y) =
      ‖rgIntegerDisplacement (x - y)‖ := by
    rw [dist_eq_norm]
    congr 1
    ext <;> simp [rgIntegerDisplacement]
  have hpair : jetKernelOneStepLineWeight κ s (u - v) ≤
      Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) := by
    unfold jetKernelOneStepLineWeight
    rw [← hdist]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem
        (Set.finite_iUnion hX).isBounded hu hv) hs)) hκ)
  exact hpair.trans
    (jetKernelOneStep_childUnionWeight_le_of_childMarks a h root z X hfields κ s hκ hs)

end TiltedIsing.Impl.RG

end
