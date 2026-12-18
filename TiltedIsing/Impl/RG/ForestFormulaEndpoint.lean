-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ForestFormulaUnordered
public import TiltedIsing.Impl.RG.ForestFormulaSimplex
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-!
# Terminal evaluation of an ordered Taylor history

Each history contribution from source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`] is the nested integral of its
iterated polynomial derivative evaluated at its terminal frozen coordinates.
This module turns the recursive integral into a single simplex integral.
-/

public section

open Classical MvPolynomial MeasureTheory

namespace TiltedIsing.Impl.RG

variable {V E : Type*} [Fintype E]

/-- Terminal coordinates of a history, with parameters explicitly indexed by
their positions in the edge list. -/
@[expose] noncomputable def forestHistoryParameterPoint (a b : E → V) :
    (es : List E) → SimpleGraph V → (E → ℝ) → (Fin es.length → ℝ) → (E → ℝ)
  | [], G, q, _ => forestTaylorPoint (forestActiveEdges a b G) q 0
  | e :: es, G, q, h => forestHistoryParameterPoint a b es (forestJoinEdge a b G e)
      (forestTaylorPoint (forestActiveEdges a b G) q (h 0)) (fun i => h i.succ)

theorem forestHistoryParameterPoint_continuous (a b : E → V) (es : List E)
    (G : SimpleGraph V) : Continuous (fun z : (E → ℝ) × (Fin es.length → ℝ) =>
      forestHistoryParameterPoint a b es G z.1 z.2) := by
  induction es generalizing G with
  | nil =>
    exact (continuous_forestTaylorPoint (forestActiveEdges a b G)).comp
      (continuous_fst.prodMk continuous_const)
  | cons e es ih =>
    exact (ih (forestJoinEdge a b G e)).comp
      (((continuous_forestTaylorPoint (forestActiveEdges a b G)).comp
        (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))).prodMk
        (continuous_pi fun i : Fin es.length =>
          (continuous_apply i.succ).comp continuous_snd))

/-- Sampling the unordered edge parameters along a history recovers the same
terminal coordinate function as the positional representation. -/
theorem forestHistoryParameterPoint_eq_point (a b : E → V) (h : Sym2 V → ℝ)
    (es : List E) (G : SimpleGraph V) (q : E → ℝ) :
    forestHistoryParameterPoint a b es G q
      (fun i => h s(a (es.get i), b (es.get i))) = forestHistoryPoint a b h es G q := by
  induction es generalizing G q with
  | nil => rfl
  | cons e es ih => exact ih _ _

/-- A recursive history integral is the nested integral of a single terminal
evaluation of its iterated derivative. -/
theorem forestHistoryIntegral_eq_nested (a b : E → V) (es : List E)
    (G : SimpleGraph V) (q : E → ℝ) (t : ℝ) (p : MvPolynomial E ℝ) :
    forestHistoryIntegral a b es G q t p =
      forestNestedIntegral es.length t (fun h =>
        eval (forestHistoryParameterPoint a b es G q h) (forestHistoryDerivative es p)) := by
  induction es generalizing G q t p with
  | nil => rfl
  | cons e es ih =>
    simp only [forestHistoryIntegral, List.length_cons, forestNestedIntegral]
    apply intervalIntegral.integral_congr
    intro s _
    exact ih _ _ _ _

/-- Each ordered Taylor contribution is an honest integral over the decreasing
parameter simplex, with no formal-integration or integrability premise. -/
theorem forestHistoryIntegral_eq_simplex (a b : E → V) (es : List E)
    (G : SimpleGraph V) (q : E → ℝ) {t : ℝ} (ht : 0 ≤ t) (p : MvPolynomial E ℝ) :
    forestHistoryIntegral a b es G q t p =
      ∫ h in forestOrderedSimplex es.length t,
        eval (forestHistoryParameterPoint a b es G q h) (forestHistoryDerivative es p) := by
  rw [forestHistoryIntegral_eq_nested, integral_forestOrderedSimplex_eq_nested es.length ht]
  exact (forestHistoryDerivative es p).continuous_eval.comp
    ((forestHistoryParameterPoint_continuous a b es G).comp
      (continuous_const.prodMk continuous_id))

end TiltedIsing.Impl.RG
