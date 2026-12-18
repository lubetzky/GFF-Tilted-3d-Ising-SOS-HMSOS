-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeWeightGluing
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFParentRows
import Mathlib.Tactic

/-! # Gluing the quotient weights on the actual selected BBF lines -/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The endpoint of each occurrence belongs to its actual owner's
complete child cluster. This also covers coincident positions. -/
theorem jetBBF_occurrence_mem_cluster {X : Type*} {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) (z : Fin N → X) (j : Fin N) :
    z j ∈ Set.range (fun k : Fin (a.words (a.owner j)).length =>
      z ((a.words (a.owner j)).get k)) :=
  ⟨a.wordSlot j, congrArg (fun j => z j) (a.get_wordSlot j)⟩

/-- Diameter gluing for any cluster of occurrences, in the original signed
BBF history order. -/
private theorem jetBBF_metric_weight_history_subset {X : Type*} [PseudoMetricSpace X] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → X)
    (Y : Set X) (hY : Y ⊆ Set.range z)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * Metric.diam Y)) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (Set.range (fun j =>
        z ((a.words i).get j)))))) *
        ∏ k : Fin h.1.val.toList.length,
          Real.exp (κ * Real.sqrt (s * dist
            (z (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val k))))
            (z (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))))) := by
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let hc := (wickSpanningTrees_isTree h.1.property).connected
  let I := {v : Fin (r + 1) // v ≠ root}
  let k (v : I) := jetKernelOneStepParentLineIndex h.1.val h.1.property root v
  let b (v : I) := Fin.castAdd n (Fin.castAdd q
    (jetKernelOneStepHistoryBlackEmbedding h.2.val (k v)))
  let w (v : I) := Fin.castAdd n (Fin.natAdd q
    (jetKernelOneStepHistoryWhiteEmbedding h.2.val (k v)))
  have he (v : I) :
      (a.owner (b v) = v.val ∧ a.owner (w v) = renormalizedAnchorParent G hc root v) ∨
      (a.owner (b v) = renormalizedAnchorParent G hc root v ∧ a.owner (w v) = v.val) := by
    exact Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints h.1.val h.1.property
      root a.blackVertex a.whiteVertex h.2 v)
  let cluster (i : Fin (r + 1)) := Set.range (fun j : Fin (a.words i).length =>
    z ((a.words i).get j))
  let A (v : I) := if a.owner (b v) = v.val then
    z (w v) else z (b v)
  let B (v : I) := if a.owner (b v) = v.val then
    z (b v) else z (w v)
  have hA (v : I) : A v ∈ cluster (renormalizedAnchorParent G hc root v) := by
    rcases he v with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [A]
      rw [ite_eq_left hb]
      have hm := jetBBF_occurrence_mem_cluster a z (w v)
      rw [hw] at hm
      exact hm
    · have hne : a.owner (b v) ≠ v.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root v).ne.symm
      dsimp only [A]
      rw [ite_eq_right hne]
      have hm := jetBBF_occurrence_mem_cluster a z (b v)
      rw [hb] at hm
      exact hm
  have hB (v : I) : B v ∈ cluster v.val := by
    rcases he v with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [B]
      rw [ite_eq_left hb]
      have hm := jetBBF_occurrence_mem_cluster a z (b v)
      rw [hb] at hm
      exact hm
    · have hne : a.owner (b v) ≠ v.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root v).ne.symm
      dsimp only [B]
      rw [ite_eq_right hne]
      have hm := jetBBF_occurrence_mem_cluster a z (w v)
      rw [hw] at hm
      exact hm
  have hsub : Y ⊆
      ⋃ i, cluster i := by
    intro x hx
    obtain ⟨j, rfl⟩ := hY hx
    exact Set.mem_iUnion.mpr ⟨a.owner _, jetBBF_occurrence_mem_cluster a z _⟩
  have hd := Metric.diam_mono hsub
    (Set.finite_iUnion (fun i => Set.finite_range _)).isBounded
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)) hκ)
  apply hm.trans
  have ht := jetKernelOneStep_weight_connected_tree G hc root cluster A B hA hB κ s hκ hs
  have hdist (v : I) : dist (A v) (B v) = dist (z (b v)) (z (w v)) := by
    dsimp only [A, B]
    split_ifs
    · exact dist_comm _ _
    · rfl
  simp_rw [hdist] at ht
  apply ht.trans_eq
  dsimp only [cluster]
  congr 1
  exact (Equiv.prod_comp (jetKernelOneStepParentLineIndex h.1.val h.1.property root)
    (fun j => Real.exp (κ * Real.sqrt (s * dist
      (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))))
      (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j))))))))

/-- W1–W2 in the original signed BBF history order. Each line endpoint
is its actual selected occurrence, rather than a chosen child anchor. -/
theorem jetBBF_metric_weight_history {X : Type*} [PseudoMetricSpace X] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → X)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * Metric.diam (Set.range (fun i : Fin n =>
      z (Fin.natAdd (q + q) i))))) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (Set.range (fun j =>
        z ((a.words i).get j)))))) *
        ∏ k : Fin h.1.val.toList.length,
          Real.exp (κ * Real.sqrt (s * dist
            (z (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val k))))
            (z (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))))) :=
  jetBBF_metric_weight_history_subset a h root z _
    (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩) κ s hκ hs

/-- A long residual displacement charges both complete-word diameters
and the actual selected tree lines. This includes a one-vertex
self-contraction, for which the tree-line product is empty. -/
theorem jetBBF_metric_winding_charge {X : Type*} [PseudoMetricSpace X] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → X)
    (s R : ℝ) (hs : 0 ≤ s) (i j : Fin (q + q + n)) (hR : R ≤ dist (z i) (z j)) :
    Real.sqrt (s * R) ≤
      (∑ v, Real.sqrt (s * Metric.diam (Set.range (fun k => z ((a.words v).get k))))) +
        ∑ k : Fin h.1.val.toList.length, Real.sqrt (s * dist
          (z (Fin.castAdd n (Fin.castAdd q
            (jetKernelOneStepHistoryBlackEmbedding h.2.val k))))
          (z (Fin.castAdd n (Fin.natAdd q
            (jetKernelOneStepHistoryWhiteEmbedding h.2.val k))))) := by
  have hdiam := Metric.dist_le_diam_of_mem (Set.finite_range z).isBounded
    (Set.mem_range_self i) (Set.mem_range_self j)
  apply (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hR.trans hdiam) hs)).trans
  have hbound := jetBBF_metric_weight_history_subset a h root z (Set.range z)
    (fun _ hx => hx) 1 s zero_le_one hs
  simpa only [one_mul, ← Real.exp_sum, ← Real.exp_add, Real.exp_le_exp] using hbound

/-- The short-image radius is expressed in the Euclidean momentum
norm. A pair outside that radius forces the corresponding reserve in
the spatial product norm. -/
theorem jetBBF_winding_charge_of_nonshort {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    (b N s : ℝ) (hs : 0 ≤ s) (i j : Fin (q + q + n))
    (hij : b * N / 4 ≤ momentumNorm (rgIntegerDisplacement (z i - z j))) :
    let x := rgIntegerDisplacement ∘ z
    Real.sqrt (s * (b * N / (4 * Real.sqrt 2))) ≤
      (∑ v, Real.sqrt (s * Metric.diam (Set.range (fun k => x ((a.words v).get k))))) +
        ∑ k : Fin h.1.val.toList.length, Real.sqrt (s * dist
          (x (Fin.castAdd n (Fin.castAdd q
            (jetKernelOneStepHistoryBlackEmbedding h.2.val k))))
          (x (Fin.castAdd n (Fin.natAdd q
            (jetKernelOneStepHistoryWhiteEmbedding h.2.val k))))) := by
  intro x
  have hsub : x i - x j = rgIntegerDisplacement (z i - z j) := by
    ext <;> simp [x, rgIntegerDisplacement, Int.cast_sub]
  apply jetBBF_metric_winding_charge a h root x s _ hs i j
  rw [dist_eq_norm, hsub]
  have hsqrt : 0 < Real.sqrt 2 := by positivity
  have hb := hij.trans (momentumNorm_le_sqrt_two_mul_productNorm (rgIntegerDisplacement (z i - z j)))
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hsqrt)).mpr
  linarith

end TiltedIsing.Impl.RG
