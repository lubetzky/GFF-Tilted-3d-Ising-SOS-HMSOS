-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaHistories
public import TiltedIsing.Impl.RG.ForestFormulaPaths
import Mathlib.Tactic

/-!
# Ordered freezing is minimum-path interpolation

At source Theorem 5.10 [`thm:truncated_expectation_bound`]; the proof of Theorem 5.10 [`thm:truncated_expectation_bound`], the interpolation coordinate is the smallest
parameter on the forest path. This module identifies the coordinates produced by
the component-merging Taylor algorithm with that interpolation, on every ordered
sector (ties included).
-/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.RG

variable {V E : Type*}

lemma forestThresholdGraph_eq_self_of_le (G : SimpleGraph V) (h : Sym2 V → ℝ)
    {s t : ℝ} (hts : t ≤ s) (hh : ∀ e ∈ G.edgeSet, s ≤ h e) :
    forestThresholdGraph G h t = G := by
  ext i j
  exact ⟨And.left, fun hij => ⟨hij, hts.trans (hh _ hij)⟩⟩

lemma forestThresholdGraph_sup_edge_of_lt (G : SimpleGraph V) (h : Sym2 V → ℝ)
    (u v : V) {t : ℝ} (ht : h s(u, v) < t) :
    forestThresholdGraph (G ⊔ SimpleGraph.edge u v) h t =
      forestThresholdGraph G h t := by
  ext i j
  constructor
  · rintro ⟨hij | hij, hw⟩
    · exact ⟨hij, hw⟩
    · rcases (SimpleGraph.edge_adj _ _ _ _).mp hij with ⟨hij, _⟩
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact False.elim (not_le_of_gt ht hw)
      · exact False.elim (not_le_of_gt ht (by simpa only [Sym2.eq_swap] using hw))
  · rintro ⟨hij, hw⟩
    exact ⟨Or.inl hij, hw⟩

/-- Adjoining an edge below all preceding edge parameters freezes exactly the
newly connected pairs at its own parameter, and preserves all older coordinates. -/
theorem forestInterpolation_sup_edge (G : SimpleGraph V) (h : Sym2 V → ℝ)
    (u v : V) (hs : h s(u, v) ∈ Set.Icc (0 : ℝ) 1)
    (hh : ∀ e ∈ G.edgeSet, h s(u, v) ≤ h e) (i j : V) :
    forestInterpolation (G ⊔ SimpleGraph.edge u v) h i j =
      if G.Reachable i j then forestInterpolation G h i j
      else if (G ⊔ SimpleGraph.edge u v).Reachable i j then h s(u, v) else 0 := by
  have hh' : ∀ e ∈ (G ⊔ SimpleGraph.edge u v).edgeSet, h s(u, v) ≤ h e := by
    intro e he
    rcases e with ⟨a, b⟩
    rcases he with he | he
    · exact hh _ he
    · rcases (SimpleGraph.edge_adj _ _ _ _).mp he with ⟨he, _⟩
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact le_rfl
      · simp only [Sym2.eq_swap]
        exact le_rfl
  by_cases hr : G.Reachable i j
  · simp only [ite_eq_left hr]
    unfold forestInterpolation
    apply intervalIntegral.integral_congr
    intro t _
    by_cases ht : t ≤ h s(u, v)
    · simp only [forestThresholdMatrix, forestThresholdGraph_eq_self_of_le G h ht hh,
        forestThresholdGraph_eq_self_of_le _ h ht hh', ite_eq_left hr,
        ite_eq_left (hr.mono le_sup_left)]
    · simp only [forestThresholdMatrix,
        forestThresholdGraph_sup_edge_of_lt G h u v (lt_of_not_ge ht)]
  · simp only [ite_eq_right hr]
    by_cases hr' : (G ⊔ SimpleGraph.edge u v).Reachable i j
    · simp only [ite_eq_left hr']
      rw [forestInterpolation]
      calc
        _ = ∫ t in (0 : ℝ)..1, if t ≤ h s(u, v) then (1 : ℝ) else 0 := by
          apply intervalIntegral.integral_congr
          intro t _
          by_cases ht : t ≤ h s(u, v)
          · simp only [forestThresholdMatrix,
              forestThresholdGraph_eq_self_of_le _ h ht hh', ite_eq_left hr', ite_eq_left ht]
          · have hn : ¬ (forestThresholdGraph G h t).Reachable i j :=
              fun ht => hr (ht.mono (forestThresholdGraph_le G h t))
            simp only [forestThresholdMatrix,
              forestThresholdGraph_sup_edge_of_lt G h u v (lt_of_not_ge ht),
              ite_eq_right hn, ite_eq_right ht]
        _ = h s(u, v) := integral_threshold_indicator hs
    · rw [ite_eq_right hr', forestInterpolation_eq_zero_of_not_reachable _ _ hr']

variable [Fintype E]

/-- The terminal frozen coordinates of a Taylor history, before polynomial
evaluation. Parameters are attached to unordered vertex pairs. -/
@[expose] noncomputable def forestHistoryPoint (a b : E → V) (h : Sym2 V → ℝ) :
    List E → SimpleGraph V → (E → ℝ) → (E → ℝ)
  | [], G, q => forestTaylorPoint (forestActiveEdges a b G) q 0
  | e :: es, G, q => forestHistoryPoint a b h es (forestJoinEdge a b G e)
      (forestTaylorPoint (forestActiveEdges a b G) q (h s(a e, b e)))

/-- Every next edge parameter is in `[0,1]` and below the parameters of all
preceding edges. This includes non-strict inequalities, hence sector boundaries. -/
@[expose] def ForestHistoryOrdered (a b : E → V) (h : Sym2 V → ℝ) :
    SimpleGraph V → List E → Prop
  | _, [] => True
  | G, e :: es => h s(a e, b e) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∀ f ∈ G.edgeSet, h s(a e, b e) ≤ h f) ∧
      ForestHistoryOrdered a b h (forestJoinEdge a b G e) es

/-- The entire terminal Taylor point is the forest interpolation matrix sampled
at pair-variable endpoints, provided already connected coordinates are correct. -/
theorem forestHistoryPoint_eq_interpolation (a b : E → V) (h : Sym2 V → ℝ)
    (es : List E) (G : SimpleGraph V) (q : E → ℝ)
    (hq : ∀ e, G.Reachable (a e) (b e) → q e = forestInterpolation G h (a e) (b e))
    (hs : ForestHistoryOrdered a b h G es) :
    forestHistoryPoint a b h es G q =
      fun e => forestInterpolation (forestHistoryGraph a b G es) h (a e) (b e) := by
  induction es generalizing G q with
  | nil =>
    funext e
    by_cases hr : G.Reachable (a e) (b e)
    · simpa [forestHistoryPoint, forestTaylorPoint, forestHistoryGraph, hr] using hq e hr
    · simp [forestHistoryPoint, forestTaylorPoint, forestHistoryGraph, hr,
        forestInterpolation_eq_zero_of_not_reachable G h hr]
  | cons e es ih =>
    apply ih _ _ _ hs.2.2
    intro f hf
    rw [forestJoinEdge, forestInterpolation_sup_edge G h (a e) (b e) hs.1 hs.2.1]
    by_cases hr : G.Reachable (a f) (b f)
    · simpa [forestTaylorPoint, hr] using hq f hr
    · have hf' : (G ⊔ SimpleGraph.edge (a e) (b e)).Reachable (a f) (b f) := hf
      simp only [forestTaylorPoint, mem_forestActiveEdges, hr, not_false_eq_true,
        ite_true, ite_false, hf']

/-- Starting from the empty graph gives precisely the minimum-path interpolation
of the final forest; no arbitrary frozen coordinates remain. -/
theorem forestHistoryPoint_from_empty (a b : E → V) (hab : ∀ e, a e ≠ b e)
    (h : Sym2 V → ℝ) (es : List E) (hs : ForestHistoryOrdered a b h ⊥ es) :
    forestHistoryPoint a b h es ⊥ (fun _ => 0) =
      fun e => forestInterpolation (forestHistoryGraph a b ⊥ es) h (a e) (b e) := by
  apply forestHistoryPoint_eq_interpolation a b h es ⊥ _ _ hs
  intro e he
  exact False.elim (hab e (by simpa using he))

end TiltedIsing.Impl.RG
