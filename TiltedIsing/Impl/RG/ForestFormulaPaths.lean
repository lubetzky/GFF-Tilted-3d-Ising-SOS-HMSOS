-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaPositivity
import Mathlib.Tactic

/-!
# Minimum-path identification of forest interpolation

The threshold representation is identified with the unique forest path, including
both disconnected pairs and the diagonal convention, as required at source Theorem 5.10 [`thm:truncated_expectation_bound`].
-/

public section

open Classical
open MeasureTheory

namespace TiltedIsing.Impl.RG

variable {V : Type*}

/-- Minimum edge weight along a walk, capped at one. The cap supplies the empty path
value one; for nonempty paths with weights in `[0,1]` it does not alter the minimum. -/
@[expose] def forestPathMinimum {G : SimpleGraph V} (h : Sym2 V → ℝ)
    {i j : V} (p : G.Walk i j) : ℝ :=
  p.edges.foldr (fun e a => min (h e) a) 1

lemma le_forestPathMinimum_iff {G : SimpleGraph V} (h : Sym2 V → ℝ)
    {i j : V} (p : G.Walk i j) (t : ℝ) :
    t ≤ forestPathMinimum h p ↔ t ≤ 1 ∧ ∀ e ∈ p.edges, t ≤ h e := by
  unfold forestPathMinimum
  induction p.edges with
  | nil => simp
  | cons e es ih => simp only [List.foldr_cons, le_min_iff, ih, List.mem_cons,
      forall_eq_or_imp]; tauto

lemma forestPathMinimum_mem_Icc {G : SimpleGraph V} (h : Sym2 V → ℝ)
    (hh : ∀ e ∈ G.edgeSet, h e ∈ Set.Icc (0 : ℝ) 1)
    {i j : V} (p : G.Walk i j) : forestPathMinimum h p ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · exact (le_forestPathMinimum_iff h p 0).mpr ⟨by norm_num,
      fun e he => (hh e (p.edges_subset_edgeSet he)).1⟩
  · unfold forestPathMinimum
    induction p.edges with
    | nil => exact le_rfl
    | cons e es ih => exact (min_le_right _ _).trans ih

/-- A threshold graph connects two vertices of a forest precisely when every edge on
its unique path passes the threshold. -/
theorem forestThreshold_reachable_iff {G : SimpleGraph V} (hG : G.IsAcyclic)
    (h : Sym2 V → ℝ) {i j : V} (p : G.Walk i j) (hp : p.IsPath) (t : ℝ) :
    (forestThresholdGraph G h t).Reachable i j ↔ ∀ e ∈ p.edges, t ≤ h e := by
  constructor
  · intro hr
    let q := hr.some.toPath
    let q' := q.val.mapLe (forestThresholdGraph_le G h t)
    have heq : q' = p := congrArg Subtype.val
      ((hG.subsingleton_path i j).elim ⟨q', q.property.mapLe _⟩ ⟨p, hp⟩)
    intro e he
    have he' : e ∈ q.val.edges := by
      have : e ∈ q'.edges := heq.symm ▸ he
      simpa only [q', SimpleGraph.Walk.edges_mapLe_eq_edges] using this
    have hed := q.val.edges_subset_edgeSet he'
    rcases e with ⟨a, b⟩
    exact hed.2
  · intro ht
    exact (p.transfer (forestThresholdGraph G h t) (fun e he => by
      have heG := p.edges_subset_edgeSet he
      rcases e with ⟨a, b⟩
      exact ⟨heG, ht _ he⟩)).reachable

/-- The threshold integral of an initial interval is its length. -/
lemma integral_threshold_indicator {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, if t ≤ a then (1 : ℝ) else 0) = a := by
  change (∫ t in (0 : ℝ)..1, Set.indicator {t : ℝ | t ≤ a} (fun _ => (1 : ℝ)) t) = a
  rw [intervalIntegral.integral_indicator ha]
  simp

/-- On a forest, the layer-cake interpolation equals the minimum of the edge weights
on the unique path. This includes the length-zero path and its diagonal value one. -/
theorem forestInterpolation_eq_pathMinimum {G : SimpleGraph V} (hG : G.IsAcyclic)
    (h : Sym2 V → ℝ) (hh : ∀ e ∈ G.edgeSet, h e ∈ Set.Icc (0 : ℝ) 1)
    {i j : V} (p : G.Walk i j) (hp : p.IsPath) :
    forestInterpolation G h i j = forestPathMinimum h p := by
  unfold forestInterpolation
  have heq : (∫ t in (0 : ℝ)..1, forestThresholdMatrix G h t i j) =
      ∫ t in (0 : ℝ)..1, if t ≤ forestPathMinimum h p then (1 : ℝ) else 0 := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht1 : t ≤ 1 := (Set.mem_uIcc.mp ht).elim (fun ht => ht.2)
      (fun ht => by linarith [ht.1, ht.2])
    simp only [forestThresholdMatrix, forestThreshold_reachable_iff hG h p hp,
      le_forestPathMinimum_iff, ht1, true_and]
  rw [heq]
  exact integral_threshold_indicator (forestPathMinimum_mem_Icc h hh p)

end TiltedIsing.Impl.RG
