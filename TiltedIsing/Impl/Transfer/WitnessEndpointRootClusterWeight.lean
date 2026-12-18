-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import Mathlib.Tactic

/-! # Keeping the insertion site inside the marked cluster -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- For each actual signed BBF history, insert the distinguished position
in the marked input cluster itself. Gluing along the selected tree lines
then controls the anchored diameter of the surviving word with the same
spatial exponent on both input and output (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_rootClusterWeight_le
    {X : Type*} [PseudoMetricSpace X] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → X) (anchor : X)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let child (i : Fin (r + 1)) := Set.range (fun j : Fin (a.words i).length =>
      z ((a.words i).get j))
    let cluster (i : Fin (r + 1)) := if i = root then insert anchor (child i) else child i
    Real.exp (κ * Real.sqrt (s * Metric.diam
      (Set.range (Fin.cons anchor (fun i : Fin n => z (Fin.natAdd (q + q) i)))))) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (cluster i)))) *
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
  let child (i : Fin (r + 1)) := Set.range (fun j : Fin (a.words i).length =>
    z ((a.words i).get j))
  let cluster (i : Fin (r + 1)) := if i = root then insert anchor (child i) else child i
  have hcluster (i : Fin (r + 1)) : child i ⊆ cluster i := by
    by_cases hi : i = root
    · simpa only [cluster, hi, ite_true] using (Set.subset_insert anchor (child i))
    · simp [cluster, hi]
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
      exact hcluster _ hm
    · have hne : a.owner (b v) ≠ v.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root v).ne.symm
      dsimp only [A]
      rw [ite_eq_right hne]
      have hm := jetBBF_occurrence_mem_cluster a z (b v)
      rw [hb] at hm
      exact hcluster _ hm
  have hB (v : I) : B v ∈ cluster v.val := by
    rcases he v with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [B]
      rw [ite_eq_left hb]
      have hm := jetBBF_occurrence_mem_cluster a z (b v)
      rw [hb] at hm
      exact hcluster _ hm
    · have hne : a.owner (b v) ≠ v.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root v).ne.symm
      dsimp only [B]
      rw [ite_eq_right hne]
      have hm := jetBBF_occurrence_mem_cluster a z (w v)
      rw [hw] at hm
      exact hcluster _ hm
  have hsub : Set.range (Fin.cons anchor (fun i : Fin n => z (Fin.natAdd (q + q) i))) ⊆
      ⋃ i, cluster i := by
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · exact Set.mem_iUnion.mpr ⟨root, by simp [cluster]⟩
    · exact Set.mem_iUnion.mpr ⟨a.owner _, hcluster _ (jetBBF_occurrence_mem_cluster a z _)⟩
  have hfinite (i : Fin (r + 1)) : (cluster i).Finite := by
    by_cases hi : i = root
    · simpa only [cluster, hi, ite_true] using (Set.finite_range _).insert anchor
    · simpa only [cluster, hi, ite_false] using Set.finite_range _
  have hd := Metric.diam_mono hsub (Set.finite_iUnion hfinite).isBounded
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
  dsimp only [cluster, child]
  congr 1
  exact (Equiv.prod_comp (jetKernelOneStepParentLineIndex h.1.val h.1.property root)
    (fun j => Real.exp (κ * Real.sqrt (s * dist
      (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))))
      (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j))))))))

/-- On the quotient, the anchored root contributes one spatial norm
factor. The powers of the shell scale are exactly those of the ordinary
relative weights on the other vertices and the selected tree lines
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_quotientRootClusterWeight_le
    (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Q[Γ]) (anchor : Q[Γ])
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) :
    let row (i : Fin (r + 1)) := fun j : Fin (a.words i).length => (z ((a.words i).get j)).2
    let W (i : Fin (r + 1)) := if i = root then
      finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor (row i))
      else finiteVolumeJetBBFPositionWeight Γ κ s (row i)
    (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
      (Fin.cons anchor (fun i => (z (Fin.natAdd (q + q) i)).2)) ≤
      (∏ i, (s ^ 2)⁻¹ * W i) * finiteVolumeJetBBFHistoryLineWeight Γ a κ s h z := by
  intro row W
  letI := finiteVolumeJetPseudoMetric Γ
  let y := fun j => (z j).2
  have hsp := witnessEndpoint_rootClusterWeight_le a h root y anchor κ s hκ hs.le
  dsimp only at hsp
  have hrow (i : Fin (r + 1)) :
      Real.exp (κ * Real.sqrt (s * Metric.diam
        (if i = root then insert anchor (Set.range (row i)) else Set.range (row i)))) = W i := by
    dsimp only [W]
    split_ifs
    · rw [← Fin.range_cons, finiteVolumeJetBBFPositionWeight, finiteVolumeJetDiameter_eq_diam]
    · rw [finiteVolumeJetBBFPositionWeight, finiteVolumeJetDiameter_eq_diam]
  change Real.exp (κ * Real.sqrt (s * Metric.diam
    (Set.range (Fin.cons anchor (fun i : Fin n => y (Fin.natAdd (q + q) i)))))) ≤ _ at hsp
  simp_rw [show ∀ i, (fun j : Fin (a.words i).length => y ((a.words i).get j)) = row i
    from fun _ => rfl, hrow] at hsp
  rw [← finiteVolumeJetDiameter_eq_diam] at hsp
  have hscale : ((s ^ 2)⁻¹) ^ (r + 1) * (s ^ 2) ^ r = (s ^ 2)⁻¹ := by
    rw [pow_succ, mul_right_comm, ← mul_pow,
      inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_pow, one_mul]
  refine (mul_le_mul_of_nonneg_left hsp (inv_nonneg.mpr (sq_nonneg s))).trans_eq ?_
  simp only [finiteVolumeJetBBFHistoryLineWeight, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let L := ∏ k : Fin h.1.val.toList.length, Real.exp (κ * Real.sqrt (s * dist
    (y (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k))))
    (y (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k))))))
  change (s ^ 2)⁻¹ * ((∏ i, W i) * L) =
    (((s ^ 2)⁻¹) ^ (r + 1) * (∏ i, W i)) * ((s ^ 2) ^ r * L)
  linear_combination -((∏ i, W i) * L) * hscale

end TiltedIsing.Impl.Transfer
