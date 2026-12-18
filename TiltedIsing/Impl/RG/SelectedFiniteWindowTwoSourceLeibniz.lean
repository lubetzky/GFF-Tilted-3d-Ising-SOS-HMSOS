-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SignedReferenceShells
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! # The allocation of two ordered source derivatives at one logarithmic order -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference

private theorem multilinear_fderiv_apply
    {I X E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : ContinuousMultilinearMap ℂ (fun _ : I => E) ℂ)
    (V : I → X → E) (x u : X) (h : ∀ i, DifferentiableAt ℂ (V i) x) :
    fderiv ℂ (fun t => M (fun i => V i t)) x u =
      ∑ i, M (Function.update (fun k => V k x) i (fderiv ℂ (V i) x u)) := by
  have hv := hasFDerivAt_pi.mpr (fun i => (h i).hasFDerivAt)
  change fderiv ℂ (M ∘ fun t i => V i t) x u = _
  rw [((M.hasFDerivAt _).comp x hv).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply,
    ContinuousLinearMap.pi_apply]

/-- At one logarithmic order, the marked derivative puts both source
directions at a single vertex or puts one at each of two distinct ordered
vertices. The summand uses the second derivative only at the shared vertex. -/
theorem packet8_twoSource_multilinear_mixedDerivative
    {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (M : ContinuousMultilinearMap ℂ (fun _ : I => E) ℂ)
    (V : I → (Fin 2 → ℂ) → E) (hV : ∀ i, AnalyticAt ℂ (V i) 0) :
    let u : Fin 2 → ℂ := Pi.single (0 : Fin 2) 1
    let v : Fin 2 → ℂ := Pi.single (1 : Fin 2) 1
    let A (k : I) := V k 0
    gmt20MixedDerivative (fun t => M (fun k => V k t)) =
      ∑ i, ∑ j, M (if j = i then
        Function.update A i (fderiv ℂ (fun t => fderiv ℂ (V i) t v) 0 u)
      else Function.update (Function.update A i (fderiv ℂ (V i) 0 v)) j (fderiv ℂ (V j) 0 u)) := by
  classical
  intro u v A
  let W (i k : I) (t : Fin 2 → ℂ) :=
    if k = i then fderiv ℂ (V i) t v else V k t
  have hD (i k : I) : DifferentiableAt ℂ (W i k) 0 := by
    unfold W
    split_ifs
    · exact (hV i).fderiv.differentiableAt.clm_apply (differentiableAt_const v)
    · exact (hV k).differentiableAt
  let G (t : Fin 2 → ℂ) := M (fun k => V k t)
  have hG : AnalyticAt ℂ G 0 :=
    M.analyticAt.comp (AnalyticAt.pi hV)
  have hNear : (fun t => fderiv ℂ G t v) =ᶠ[𝓝 0] fun t => ∑ i, M (fun k => W i k t) := by
    have hv : ∀ᶠ t in 𝓝 (0 : Fin 2 → ℂ), ∀ i, AnalyticAt ℂ (V i) t :=
      (eventually_all (ι := I)).mpr (fun i => (hV i).eventually_analyticAt)
    filter_upwards [hv] with t ht
    change fderiv ℂ (fun t => M (fun k => V k t)) t v = _
    rw [multilinear_fderiv_apply M V t v (fun i => (ht i).differentiableAt)]
    exact Finset.sum_congr rfl fun i _ => congrArg M (funext fun k => by
      by_cases h : k = i
      · subst k
        simp [W]
      · simp [W, h])
  have hEval : fderiv ℂ (fun t => fderiv ℂ G t v) 0 u =
      fderiv ℂ (fderiv ℂ G) 0 u v := by
    rw [fderiv_clm_apply hG.fderiv.differentiableAt (differentiableAt_const v)]
    simp
  change iteratedFDeriv ℂ 2 G 0 _ = _
  rw [iteratedFDeriv_two_apply]
  change fderiv ℂ (fderiv ℂ G) 0 u v = _
  have hTerms (i : I) : DifferentiableAt ℂ (fun t => M (fun k => W i k t)) 0 :=
    (M.hasFDerivAt _).differentiableAt.comp 0 (differentiableAt_pi.mpr (hD i))
  rw [← hEval, hNear.fderiv_eq,
    fderiv_fun_sum (u := Finset.univ) (fun i _ => hTerms i), ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [multilinear_fderiv_apply M (W i) 0 u (hD i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl]
    congr 1
    funext k
    by_cases hk : k = i
    · subst k
      simp [W]
    · simp [W, A, hk]
  · rw [ite_eq_right h]
    congr 1
    have hW : W i j = V j := by
      funext t
      simp [W, h]
    rw [hW]
    congr 1
    funext k
    simp [W, A, Function.update_apply]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
