-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInputRevised
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # Joint directions for the finite UV Taylor coefficient -/

public section

open Filter
open scoped Topology ContDiff

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

private theorem mixedDerivative_slice {m : ℕ} {F : ℂ × (Fin m → ℂ) → ℂ}
    (g : ℂ) (h : AnalyticAt ℂ F (g, 0)) :
    gmt20MixedDerivative (fun t => F (g, t)) =
      iteratedFDeriv ℂ m F (g, 0) (fun i => (0, Pi.single i 1)) := by
  let E := Fin m → ℂ
  let A := ContinuousLinearMap.inr ℂ ℂ E
  let f : ℂ × E → ℂ := fun x => F ((g, 0) + x)
  have hf : AnalyticAt ℂ f 0 := by
    let shift : ℂ × E → ℂ × E := fun x => (g, 0) + x
    have hs : AnalyticAt ℂ shift 0 :=
      analyticAt_const.fun_add ((ContinuousLinearMap.id ℂ (ℂ × E)).analyticAt _)
    have hF : AnalyticAt ℂ F (shift 0) := by simpa [shift] using h
    exact hF.comp hs
  obtain ⟨p, hp⟩ := hf
  have hp' : HasFPowerSeriesAt f p (A 0) := by simpa only [map_zero] using hp
  obtain ⟨_, hA⟩ := hp'.compContinuousLinearMap
  have a := hA.iteratedFDeriv_eq_sum_of_completeSpace (fun i => Pi.single i 1)
  obtain ⟨_, hpBall⟩ := hp
  have b := hpBall.iteratedFDeriv_eq_sum_of_completeSpace (fun i => (0, Pi.single i 1))
  have hc : f ∘ A = fun t => F (g, t) := by
    funext t
    simp [f, A]
  rw [hc] at a
  have ht : iteratedFDeriv ℂ m f 0 = iteratedFDeriv ℂ m F (g, 0) := by
    simpa only [add_zero, f] using
      (iteratedFDeriv_comp_add_left (f := F) m (g, (0 : E)) 0)
  rw [gmt20MixedDerivative, a, ← ht]
  refine Eq.trans ?_ b.symm
  apply Finset.sum_congr rfl
  intro σ _
  simp only [FormalMultilinearSeries.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1

/-- The nested coupling and source derivatives use a single joint jet.
The word consists of the coupling direction followed by the independently
labelled source directions. -/
theorem taylorV2_eq_jointIteratedFDeriv {m : ℕ} (r : ℕ) (raw : ℂ → (Fin m → ℂ) → ℂ)
    (h : AnalyticAt ℂ (fun z : ℂ × (Fin m → ℂ) => raw z.1 z.2) 0) :
    let w (i : Fin (m+r)) : ℂ × (Fin m → ℂ) :=
      if hi : i.val < r then (1, 0) else (0, Pi.single ⟨i.val-r, by omega⟩ 1)
    taylorV2 r raw = ((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹ *
      iteratedFDeriv ℂ (m+r) (fun z : ℂ × (Fin m → ℂ) => raw z.1 z.2) 0 w := by
  let E := Fin m → ℂ
  let F : ℂ × E → ℂ := fun z => raw z.1 z.2
  let w (k : ℕ) (i : Fin (m+k)) : ℂ × E :=
    if hi : i.val < k then (1, 0) else (0, Pi.single ⟨i.val-k, by omega⟩ 1)
  let line : ℂ →L[ℂ] ℂ × E := ContinuousLinearMap.inl ℂ ℂ E
  have hnear : ∀ᶠ g : ℂ in 𝓝 0, AnalyticAt ℂ F (g, 0) := by
    simpa only [line, ContinuousLinearMap.inl_apply] using
      (line.continuous.tendsto' 0 0 (map_zero line)).eventually h.eventually_analyticAt
  have hjet (k : ℕ) :
      (iteratedDeriv k fun g => gmt20MixedDerivative (raw g)) =ᶠ[𝓝 0]
        fun g => iteratedFDeriv ℂ (m+k) F (g, 0) (w k) := by
    induction k with
    | zero =>
      filter_upwards [hnear] with g hg
      simpa [w, F] using mixedDerivative_slice g hg
    | succ k ih =>
      rw [iteratedDeriv_succ]
      refine ih.deriv.trans ?_
      filter_upwards [hnear] with g hg
      let K : ℂ × E → ℂ := fun z => iteratedFDeriv ℂ (m+k) F z (w k)
      have hd : DifferentiableAt ℂ (iteratedFDeriv ℂ (m+k) F) (g, 0) :=
        (hg.contDiffAt (n := ω)).differentiableAt_iteratedFDeriv (by simp)
      have hK : DifferentiableAt ℂ K (g, 0) := hd.continuousMultilinear_apply_const (w k)
      have hline := hK.hasFDerivAt.comp_hasDerivAt g
        ((hasDerivAt_id g).prodMk (hasDerivAt_const g (0 : E)))
      change deriv (fun z : ℂ => K (z, 0)) g = _
      calc
        _ = fderiv ℂ K (g, 0) (1, 0) := hline.deriv
        _ = iteratedFDeriv ℂ (m+k+1) F (g, 0) (Fin.cons (1, 0) (w k)) :=
          (hd.iteratedFDeriv_succ_apply_left'
            (m := Fin.cons ((1 : ℂ), (0 : E)) (w k))).symm
        _ = _ := ?_
      congr 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [w]
      · by_cases hj : j.val < k
        · simp [w, hj, show j.val + 1 < k + 1 by omega]
        · simp [w, hj, show ¬ j.val + 1 < k + 1 by omega,
            show j.val + 1 - (k + 1) = j.val - k by omega]
  exact congrArg (((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹ * ·) (hjet r).eq_of_nhds

end TiltedIsing.Impl.RG.Weak51
