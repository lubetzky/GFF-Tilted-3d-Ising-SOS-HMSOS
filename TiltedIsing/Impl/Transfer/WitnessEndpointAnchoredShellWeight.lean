-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedWeight
import Mathlib.Tactic

/-! # Spatial weights rooted at the distinguished insertion site -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- The anchor-to-pivot displacement is paid once by the marked word.
The rest of the anchored quotient diameter is paid by the actual child
diameters and selected tree lines of the lifted BBF history (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_anchoredWeight_le {r q n : ℕ}
    (Γ : AddSubgroup (ℤ × ℤ))
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : Fin (a.words root).length)
    (z : Fin (q + q + n) → ℤ × ℤ) (x : ℤ × ℤ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    finiteVolumeJetBBFPositionWeight Γ κ s
        (fun i : Fin (n + 1) => (Fin.cases x (fun j => z (Fin.natAdd (q + q) j)) i :
          (ℤ × ℤ) ⧸ Γ)) ≤
      jetKernelOneStepLineWeight κ s (x - z ((a.words root).get pivot)) *
        ((∏ i, jetPositionWeight κ s (fun j => z ((a.words i).get j))) *
          ∏ k : Fin h.1.val.toList.length,
            jetKernelOneStepLineWeight κ s
              (z (Fin.castAdd n (Fin.castAdd q
                (jetKernelOneStepHistoryBlackEmbedding h.2.val k))) -
              z (Fin.castAdd n (Fin.natAdd q
                (jetKernelOneStepHistoryWhiteEmbedding h.2.val k))))) := by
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
  let X (i : Fin (r + 1)) := Set.range (fun j : Fin (a.words i).length =>
    rgIntegerDisplacement (z ((a.words i).get j)))
  let A (v : I) := if a.owner (b v) = v.val then
    rgIntegerDisplacement (z (w v)) else rgIntegerDisplacement (z (b v))
  let B (v : I) := if a.owner (b v) = v.val then
    rgIntegerDisplacement (z (b v)) else rgIntegerDisplacement (z (w v))
  have hA (v : I) : A v ∈ X (renormalizedAnchorParent G hc root v) := by
    rcases he v with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [A]
      rw [ite_eq_left hb]
      have hm := jetKernelOneStep_occurrence_mem_cluster a z (w v)
      rw [hw] at hm
      exact hm
    · have hne : a.owner (b v) ≠ v.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root v).ne.symm
      dsimp only [A]
      rw [ite_eq_right hne]
      have hm := jetKernelOneStep_occurrence_mem_cluster a z (b v)
      rw [hb] at hm
      exact hm
  have hB (v : I) : B v ∈ X v.val := by
    rcases he v with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [B]
      rw [ite_eq_left hb]
      have hm := jetKernelOneStep_occurrence_mem_cluster a z (b v)
      rw [hb] at hm
      exact hm
    · have hne : a.owner (b v) ≠ v.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root v).ne.symm
      dsimp only [B]
      rw [ite_eq_right hne]
      have hm := jetKernelOneStep_occurrence_mem_cluster a z (w v)
      rw [hw] at hm
      exact hm
  let U := ⋃ i, X i
  let p := rgIntegerDisplacement (z ((a.words root).get pivot))
  let x' := rgIntegerDisplacement x
  have hU : Bornology.IsBounded U := (Set.finite_iUnion (fun i => Set.finite_range _)).isBounded
  have hp : p ∈ U := Set.mem_iUnion.mpr ⟨root, pivot, rfl⟩
  have hdiam : Metric.diam (insert x' U) ≤ dist x' p + Metric.diam U := by
    refine Metric.diam_le_of_forall_dist_le (add_nonneg dist_nonneg Metric.diam_nonneg) ?_
    intro u hu v hv
    rcases Set.mem_insert_iff.mp hu with rfl | hu <;>
      rcases Set.mem_insert_iff.mp hv with rfl | hv
    · simp only [dist_self]
      positivity
    · exact (dist_triangle _ p _).trans
        (add_le_add_right (Metric.dist_le_diam_of_mem hU hp hv) _)
    · rw [dist_comm u x']
      exact (dist_triangle _ p _).trans
        (add_le_add_right (Metric.dist_le_diam_of_mem hU hp hu) _)
    · exact (Metric.dist_le_diam_of_mem hU hu hv).trans (le_add_of_nonneg_left dist_nonneg)
  let out : Fin (n + 1) → ℤ × ℤ := Fin.cases x (fun j => z (Fin.natAdd (q + q) j))
  have hsub : Set.range (fun j => rgIntegerDisplacement (out j)) ⊆ insert x' U := by
    rintro _ ⟨j, rfl⟩
    refine Fin.cases (Set.mem_insert _ _) (fun k => ?_) j
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr
      ⟨a.owner _, jetKernelOneStep_occurrence_mem_cluster a z _⟩)
  have hbound : finiteVolumeJetDiameter Γ (fun j => (out j : (ℤ × ℤ) ⧸ Γ)) ≤
      dist x' p + Metric.diam U := by
    refine (finiteVolumeJetDiameter_le_lift Γ out).trans ?_
    rw [jetKernelOneStep_diameter_eq_range]
    exact (Metric.diam_mono hsub (hU.insert x')).trans hdiam
  have hsplit : Real.sqrt (s * finiteVolumeJetDiameter Γ
      (fun j => (out j : (ℤ × ℤ) ⧸ Γ))) ≤
      Real.sqrt (s * dist x' p) + Real.sqrt (s * Metric.diam U) := by
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbound hs)).trans ?_
    rw [mul_add]
    have h₁ := Real.sq_sqrt (mul_nonneg hs (dist_nonneg (x := x') (y := p)))
    have h₂ := Real.sq_sqrt (mul_nonneg hs (Metric.diam_nonneg (s := U)))
    have h₃ := Real.sq_sqrt
      (add_nonneg (mul_nonneg hs (dist_nonneg (x := x') (y := p)))
        (mul_nonneg hs (Metric.diam_nonneg (s := U))))
    nlinarith [Real.sqrt_nonneg (s * dist x' p), Real.sqrt_nonneg (s * Metric.diam U),
      mul_nonneg (Real.sqrt_nonneg (s * dist x' p)) (Real.sqrt_nonneg (s * Metric.diam U))]
  have hxp : dist x' p = ‖rgIntegerDisplacement (x - z ((a.words root).get pivot))‖ := by
    rw [dist_eq_norm]
    congr 1
    ext <;> simp [x', p, rgIntegerDisplacement]
  have hglue := jetKernelOneStep_weight_connected_tree G hc root X A B hA hB κ s hκ hs
  have hdist (v : I) : dist (A v) (B v) =
      ‖rgIntegerDisplacement (z (b v) - z (w v))‖ := by
    have hdif (u v : ℤ × ℤ) : rgIntegerDisplacement (u - v) =
        rgIntegerDisplacement u - rgIntegerDisplacement v := by
      ext <;> simp [rgIntegerDisplacement]
    dsimp only [A, B]
    split_ifs
    · rw [dist_comm, dist_eq_norm, hdif]
    · rw [dist_eq_norm, hdif]
  dsimp only [X] at hglue
  simp_rw [← jetKernelOneStep_diameter_eq_range, hdist] at hglue
  have hline := (Equiv.prod_comp
    (jetKernelOneStepParentLineIndex h.1.val h.1.property root)
    (fun j => jetKernelOneStepLineWeight κ s
      (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))) -
        z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))))).symm
  have hout : (fun i : Fin (n + 1) => (Fin.cases x
      (fun j => z (Fin.natAdd (q + q) j)) i : (ℤ × ℤ) ⧸ Γ)) =
      (fun j => (out j : (ℤ × ℤ) ⧸ Γ)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [hout]
  unfold finiteVolumeJetBBFPositionWeight
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsplit hκ)).trans ?_
  rw [mul_add, Real.exp_add, hxp]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [hline]
  exact hglue

end TiltedIsing.Impl.Transfer
