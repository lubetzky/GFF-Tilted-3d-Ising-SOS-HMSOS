-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkJoin
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSteinerJoin
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointGeometry
import TiltedIsing.Impl.RG.JetKernelOneStepTreeWeights
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Comparison with the Euclidean Steiner weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

private theorem wickSpatialLength_sites_le_treeCost {r : ℕ}
    (s : ℝ) (hs : 0 ≤ s) (x : Fin (r + 1) → ℤ × ℤ)
    (T : SimpleGraph (Fin (r + 1))) (hT : T.IsTree) :
    wickSpatialLength (wickSpatialSites s x) ≤ conditionalRGPositionTreeCost s x T := by
  classical
  obtain ⟨e, he, hp⟩ := jetKernelOneStep_tree_order T hT.connected 0
  let ev := jetKernelOneStepNonrootEquiv e 0 he
  let p (i : Fin r) : Fin (r + 1) :=
    e.symm (renormalizedAnchorParent T hT.connected 0 (ev i))
  have hp' (i : Fin r) : (p i).val ≤ i.val := by
    have h := hp (ev i)
    change (p i).val < (e.symm (e i.succ)).val at h
    simpa only [e.symm_apply_apply, Fin.val_succ, Nat.lt_add_one_iff] using h
  let f (i : Fin (r + 1)) := s • rgIntegerDisplacement (x (e i))
  have hS : Finset.univ.biUnion (fun i => {f i}) = wickSpatialSites s x := by
    ext a
    simp only [wickSpatialSites, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_singleton, f]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, hi.symm⟩
    · rintro ⟨i, hi⟩
      exact ⟨e.symm i, by simpa only [e.apply_symm_apply] using hi.symm⟩
  have h0 (a : ℝ × ℝ) : wickSpatialLength {a} = 0 := by
    rw [wickSpatialLength_eq_sqrt_diam _ (by simp), Finset.coe_singleton,
      Metric.diam_singleton, Real.sqrt_zero]
  have h := wickSpatialLength_le_of_parent_before (fun i => {f i}) p hp'
    (fun i => f (p i)) (fun i => f i.succ) (fun _ => Finset.mem_singleton_self _)
    (fun _ => Finset.mem_singleton_self _)
  simp only [hS, h0, Finset.sum_const_zero, zero_add] at h
  refine h.trans ?_
  let E := ev.trans (Equiv.ofBijective _ (renormalizedAnchorParentEdge_bijective T hT 0))
  calc
    _ ≤ ∑ i : Fin r, initialEndpoint_scaledSym2Cost s x (E i).val := by
      apply Finset.sum_le_sum
      intro i _
      rw [dist_comm]
      have hpv : e (p i) = renormalizedAnchorParent T hT.connected 0 (ev i) :=
        e.apply_symm_apply _
      change Real.sqrt (dist (f i.succ) (f (p i))) ≤
        conditionalRGScaledEdgeLength s (x (e i.succ))
          (x (renormalizedAnchorParent T hT.connected 0 (ev i)))
      rw [← hpv]
      exact wickSpatial_scaledEdge_le s hs _ _
    _ = ∑ j : T.edgeSet, initialEndpoint_scaledSym2Cost s x j.val :=
      E.sum_comp (fun j => initialEndpoint_scaledSym2Cost s x j.val)
    _ = _ := by
      rw [initialEndpoint_positionTreeCost_eq]
      exact (Finset.sum_subtype _ (fun _ => SimpleGraph.mem_edgeFinset) _).symm

/-- The spanning-tree weight controls the spatial cover at the
same scale and at the same rate, including repeated sites. -/
theorem wickSpatialLength_sites_le_endpointLength {n : ℕ} (hn : 0 < n)
    (s : ℝ) (hs : 0 ≤ s) (x : Fin n → ℤ × ℤ) :
    wickSpatialLength (wickSpatialSites s x) ≤ conditionalRGPositionTreeLength s x := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨T, _, hT⟩ := (SimpleGraph.connected_top (V := Fin (r + 1))).exists_isTree_le
  have hne : {v : ℝ | ∃ U : SimpleGraph (Fin (r + 1)), U.IsTree ∧
      v = conditionalRGPositionTreeCost s x U}.Nonempty :=
    ⟨conditionalRGPositionTreeCost s x T, T, hT, rfl⟩
  unfold conditionalRGPositionTreeLength
  apply le_csInf hne
  rintro _ ⟨U, hU, rfl⟩
  exact wickSpatialLength_sites_le_treeCost s hs x U hU

/-- The cover weight controls the Euclidean Steiner length of the
entire retained word. The fixed geometric factor is used at the norm
comparison and does not accumulate over vertices. -/
theorem wickSteinerLength_le_wickSpatialLength {n : ℕ} (hn : 0 < n)
    (s : ℝ) (x : Fin n → ℤ × ℤ) :
    referenceUV_steinerLength (wickSteinerSites s x) ≤
      (3 * Real.sqrt (Real.sqrt 2)) * wickSpatialLength (wickSpatialSites s x) := by
  classical
  let e := Complex.equivRealProd.symm
  let S := wickSpatialSites s x
  have ha (i : Fin n) : e (s • rgIntegerDisplacement (x i)) = s • jetShellSite (x i) := by
    apply Complex.equivRealProd.injective
    rw [Complex.equivRealProd.apply_symm_apply]
    change s • rgIntegerDisplacement (x i) = Complex.equivRealProdLm (s • jetShellSite (x i))
    rw [map_smul]
    rfl
  have hS : S.map e.toEmbedding = wickSteinerSites s x := by
    rw [Finset.map_eq_image]
    simp only [S, wickSpatialSites, wickSteinerSites, Finset.image_image]
    exact congrArg (fun f : Fin n → ℂ => Finset.univ.image f) (funext ha)
  have hnS : S.Nonempty :=
    ⟨_, Finset.mem_image.mpr ⟨(⟨0, hn⟩ : Fin n), Finset.mem_univ _, rfl⟩⟩
  have he (a b : ℝ × ℝ) :
      dist (e a) (e b) ≤ Real.sqrt 2 * dist a b := by
    have h := Complex.antilipschitz_equivRealProd.le_mul_dist (e a) (e b)
    simpa only [e, Complex.equivRealProd.apply_symm_apply, Real.coe_sqrt, NNReal.coe_ofNat] using h
  rw [← hS]
  calc
    _ ≤ Real.sqrt (Real.sqrt 2) * referenceUV_steinerLength S :=
      referenceUV_steinerLength_map_le e _ (Real.sqrt_nonneg _) he S hnS
    _ ≤ Real.sqrt (Real.sqrt 2) * (3 * wickSpatialLength S) :=
      mul_le_mul_of_nonneg_left (steinerLength_le_three_wickSpatialLength S hnS) (Real.sqrt_nonneg _)
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
