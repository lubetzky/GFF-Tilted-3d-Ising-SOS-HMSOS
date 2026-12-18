-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteSpatial
import TiltedIsing.Impl.RG.JetKernelOneStepTreeWeights
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! # Diameter gluing for the labelled BBF tree

The finite Taylor remainder is naturally bounded in a diameter weight.
This weight can be used in the same pinned cluster bound as the Steiner
weight. Each edge still contributes its original tree-line factor.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG

/-- The diameter weights of incoming supports and the lengths of the
chosen Wick lines pay for the diameter of their union. -/
theorem labelledTree_diameterWeight_le {E : Type*} [PseudoMetricSpace E] [DecidableEq E]
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) {r : ℕ}
    (T : {T : Finset (ForestPair (Fin (r + 1))) // T ∈ wickSpanningTrees})
    (X : Fin (r + 1) → Finset E) (a b : Fin r → E)
    (ha : ∀ j, a j ∈ X (firstTreeLabelledParent T j)) (hb : ∀ j, b j ∈ X j.succ) :
    Real.exp (κ * Real.sqrt (s * Metric.diam (↑(Finset.univ.biUnion X) : Set E))) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (↑(X i) : Set E)))) *
        ∏ j, Real.exp (κ * Real.sqrt (s * dist (a j) (b j))) := by
  let G := firstTreeWickGraph T.val
  have hconn : G.Connected := (wickSpanningTrees_isTree T.property).connected
  let rank := G.dist 0
  let e := Tuple.sort rank
  have he : Monotone (rank ∘ e) := Tuple.monotone_sort rank
  have horder (i j : Fin (r + 1)) (hij : rank i < rank j) : e.symm i < e.symm j := by
    by_contra! h
    have h' := he h
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h'
    exact (not_le_of_gt hij) h'
  have h0 : e 0 = 0 := by
    by_contra h
    have hp : rank 0 < rank (e 0) := by
      simpa only [rank, SimpleGraph.dist_self] using hconn.pos_dist_of_ne (Ne.symm h)
    have h' := horder _ _ hp
    rw [Equiv.symm_apply_apply] at h'
    exact Fin.not_lt_zero _ h'
  let v := jetKernelOneStepNonrootEquiv e 0 h0
  let u := jetKernelOneStepNonrootEquiv (Equiv.refl (Fin (r + 1))) 0 rfl
  let σ := v.trans u.symm
  have hσ (j : Fin r) : (σ j).succ = e j.succ := by
    exact congrArg Subtype.val (u.apply_symm_apply (v j))
  let parent (j : Fin r) := e.symm (firstTreeLabelledParent T (σ j))
  have hp (j : Fin r) : (parent j).val ≤ j.val := by
    have hh : rank (firstTreeLabelledParent T (σ j)) < rank (σ j).succ := by
      have hdist := (firstTreeLabelledParent_spec T (σ j)).2
      dsimp only [rank, G]
      omega
    have h := horder _ _ hh
    rw [hσ, Equiv.symm_apply_apply] at h
    exact Nat.le_of_lt_succ h
  have hui : (↑(Finset.univ.biUnion X) : Set E) = ⋃ i, (↑(X (e i)) : Set E) := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by simpa only [e.apply_symm_apply] using hi⟩,
      fun ⟨i, hi⟩ => ⟨e i, hi⟩⟩
  rw [hui]
  have h := jetKernelOneStep_weight_tree_fin r (fun i => (↑(X (e i)) : Set E)) parent hp
    (a ∘ σ) (b ∘ σ)
    (fun i => by simpa only [parent, Function.comp_apply, Equiv.apply_symm_apply,
      Finset.mem_coe] using ha (σ i))
    (fun i => by simpa only [← hσ i, Function.comp_apply, Finset.mem_coe] using hb (σ i))
    κ s hκ hs
  simp only [Function.comp_apply] at h
  rw [Equiv.prod_comp e (fun i => Real.exp (κ * Real.sqrt (s * Metric.diam (↑(X i) : Set E)))),
    Equiv.prod_comp σ (fun j => Real.exp (κ * Real.sqrt (s * dist (a j) (b j))))] at h
  exact h

end TiltedIsing.Impl.Reference.SiteCluster
