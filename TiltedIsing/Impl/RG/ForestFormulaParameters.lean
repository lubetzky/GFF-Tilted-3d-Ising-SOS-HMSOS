-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaCollection
public import TiltedIsing.Impl.RG.ForestFormulaContinuity
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-!
# Parameters on an unordered forest

The cube of a forest is indexed by its actual edge set. Its parameters extend
by zero to unselected unordered vertex pairs. This extension is continuous and
recovers each selected edge parameter exactly. Ordered histories then evaluate
at the actual minimum-path interpolation, not at an independent surrogate.
-/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V E : Type*} [Fintype E]

/-- Edge parameters on the entire unordered-pair carrier, with value zero on
pairs not selected by the forest. In the simple pair-variable application there
is at most one summand for each pair. -/
@[expose] noncomputable def forestEdgeParameters (a b : E → V) (S : Finset E)
    (h : S → ℝ) (q : Sym2 V) : ℝ :=
  ∑ e : S, if q = s(a e, b e) then h e else 0

theorem forestEdgeParameters_apply (a b : E → V)
    (hinj : Function.Injective (fun e => s(a e, b e))) (S : Finset E)
    (h : S → ℝ) (e : S) : forestEdgeParameters a b S h s(a e, b e) = h e := by
  unfold forestEdgeParameters
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ hfe
    have hn : s(a e, b e) ≠ s(a f, b f) :=
      fun heq => hfe (Subtype.ext (hinj heq).symm)
    simp only [ite_eq_right hn]
  · simp

theorem continuous_forestEdgeParameters (a b : E → V) (S : Finset E) :
    Continuous (forestEdgeParameters a b S) := by
  apply continuous_pi
  intro q
  apply continuous_finset_sum
  intro e _
  by_cases hq : q = s(a e, b e)
  · simpa only [ite_eq_left hq] using (continuous_apply e : Continuous fun h : S → ℝ => h e)
  · simpa only [ite_eq_right hq] using (continuous_const : Continuous fun _ : S → ℝ => (0 : ℝ))

/-- Decreasing edge parameters make the component-merging history ordered in
the sense needed by the freezing/interpolation identification. -/
theorem forestHistoryOrdered_of_pairwise (a b : E → V) (h : Sym2 V → ℝ)
    (es : List E) (G : SimpleGraph V)
    (hc : ∀ e ∈ es, h s(a e, b e) ∈ Set.Icc (0 : ℝ) 1)
    (hG : ∀ e ∈ es, ∀ f ∈ G.edgeSet, h s(a e, b e) ≤ h f)
    (hp : es.Pairwise (fun e f => h s(a f, b f) ≤ h s(a e, b e))) :
    ForestHistoryOrdered a b h G es := by
  induction es generalizing G with
  | nil => trivial
  | cons e es ih =>
    refine ⟨hc e List.mem_cons_self, hG e List.mem_cons_self,
      ih _ (fun f hf => hc f (List.mem_cons_of_mem e hf)) ?_ hp.of_cons⟩
    intro f hf q hq
    rcases q with ⟨u, v⟩
    rcases hq with hq | hq
    · exact hG f (List.mem_cons_of_mem e hf) _ hq
    · rcases (SimpleGraph.edge_adj _ _ _ _).mp hq with ⟨hq, _⟩
      have hfe := (List.pairwise_cons.mp hp).1 f hf
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hfe
      · simpa only [Sym2.eq_swap] using hfe

/-- The positional terminal evaluation is the forest interpolation
whenever its edge parameters are decreasing. -/
theorem forestHistoryParameterPoint_eq_interpolation (a b : E → V)
    (hab : ∀ e, a e ≠ b e) (h : Sym2 V → ℝ) (es : List E)
    (hc : ∀ e ∈ es, h s(a e, b e) ∈ Set.Icc (0 : ℝ) 1)
    (hp : es.Pairwise (fun e f => h s(a f, b f) ≤ h s(a e, b e))) :
    forestHistoryParameterPoint a b es ⊥ (fun _ => 0)
      (fun i => h s(a (es.get i), b (es.get i))) =
      fun e => forestInterpolation (forestHistoryGraph a b ⊥ es) h (a e) (b e) := by
  rw [forestHistoryParameterPoint_eq_point]
  apply forestHistoryPoint_from_empty a b hab h es
  exact forestHistoryOrdered_of_pairwise a b h es ⊥ hc (by simp) hp

/-- Forest derivatives composed with the actual minimum-path interpolation are
continuous on the forest parameter cube (in fact, on the entire parameter space). -/
theorem continuous_forestDerivative_interpolation (a b : E → V) (S : Finset E)
    (hS : (forestEdgeSetGraph a b S).IsAcyclic) (p : MvPolynomial E ℝ) :
    Continuous (fun h : S → ℝ => MvPolynomial.eval
      (fun e => forestInterpolation (forestEdgeSetGraph a b S)
        (forestEdgeParameters a b S h) (a e) (b e)) (forestDerivative S p)) := by
  apply (forestDerivative S p).continuous_eval.comp
  apply continuous_pi
  intro e
  exact (continuous_forestInterpolation hS (a e) (b e)).comp
    (continuous_forestEdgeParameters a b S)

end TiltedIsing.Impl.RG
