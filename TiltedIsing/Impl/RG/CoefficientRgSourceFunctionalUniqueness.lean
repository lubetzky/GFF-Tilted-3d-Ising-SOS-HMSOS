-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! # Identify the source limits attached to a common canonical law -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology Transfer

/-- Two bulk responses for the same matching law have the same source
functional on the intersection of their polydiscs. The edge cumulants
determine all Taylor coefficients and the source constants are zero
(Theorem 5.34 [`thm:bulk-source-functional`]; eq. (5.56) [`eq:tuned-sector-source`]). -/
theorem CoefficientRgBulkSourceResponseData.limit_eq_on_common_disc
    {L : StationaryErgodicLozengeLaw} (R S : CoefficientRgBulkSourceResponseData L)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E)
    (hR : ‖A‖ < (R.sourceFunctional E).radius)
    (hS : ‖A‖ < (S.sourceFunctional E).radius) :
    (R.sourceFunctional E).limit A = (S.sourceFunctional E).limit A := by
  classical
  let f := R.sourceFunctional E
  let g := S.sourceFunctional E
  have hcoeff (n : ℕ) :
      coefficientRgSourceTaylorReadout f.limit (m := n) =
        coefficientRgSourceTaylorReadout g.limit (m := n) := by
    funext w
    unfold coefficientRgSourceTaylorReadout
    cases n with
    | zero => simp only [iteratedFDeriv_zero_apply, f.vanishes_at_zero, g.vanishes_at_zero]
    | succ n =>
      let e (i : Fin (n + 1)) := (w i).val
      have he : ∀ i, e i ∈ E := fun i => (w i).property
      have hn : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      have hd := (R.coefficient_is_source_derivative E (n + 1) hn e he).symm.trans
        ((R.cumulant_eq (n + 1) hn e).symm.trans ((S.cumulant_eq (n + 1) hn e).trans
          (S.coefficient_is_source_derivative E (n + 1) hn e he)))
      exact congrArg ((Nat.factorial (n + 1) : ℂ)⁻¹ * ·) hd
  obtain ⟨p, rp, hp⟩ := f.analytic (0 : CoefficientRgFiniteSource E)
    (by simpa only [Set.mem_ofPred, norm_zero] using f.radius_pos)
  obtain ⟨q, rq, hq⟩ := g.analytic (0 : CoefficientRgFiniteSource E)
    (by simpa only [Set.mem_ofPred, norm_zero] using g.radius_pos)
  have heq : f.limit =ᶠ[𝓝 0] g.limit := by
    filter_upwards [Metric.eball_mem_nhds (0 : CoefficientRgFiniteSource E) hp.r_pos,
      Metric.eball_mem_nhds (0 : CoefficientRgFiniteSource E) hq.r_pos] with x hpx hqx
    have hs := coefficientRgSourceTaylor_hasSum_of_powerSeries hp hpx
    have ht := coefficientRgSourceTaylor_hasSum_of_powerSeries hq hqx
    exact (hs.congr_fun (fun n => by rw [hcoeff n])).unique ht
  let U := Metric.ball (0 : CoefficientRgFiniteSource E) (min f.radius g.radius)
  have hsubf : U ⊆ {x | ‖x‖ < f.radius} := by
    intro x hx
    change dist x 0 < min f.radius g.radius at hx
    exact (by simpa only [dist_zero_right] using hx.trans_le (min_le_left _ _) : ‖x‖ < f.radius)
  have hsubg : U ⊆ {x | ‖x‖ < g.radius} := by
    intro x hx
    change dist x 0 < min f.radius g.radius at hx
    exact (by simpa only [dist_zero_right] using hx.trans_le (min_le_right _ _) : ‖x‖ < g.radius)
  exact (f.analytic.mono hsubf).eqOn_of_preconnected_of_eventuallyEq (g.analytic.mono hsubg)
    (convex_ball _ _).isPreconnected (Metric.mem_ball_self (lt_min f.radius_pos g.radius_pos))
    heq (by simpa only [U, Metric.mem_ball, dist_zero_right] using lt_min hR hS)

end TiltedIsing.Impl.RG
