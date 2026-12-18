-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-! # Joint termwise source differentiation from a normal envelope

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. The Schwarz bound on a ball around each source point
pays the derivative from the spare radius. This treats the actual
original summands, not only their Taylor expansion or scalar slices.
-/

@[expose] public section
open Classical
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG

/-- A normal envelope for entire scalar source terms permits their
joint Fréchet derivatives to be summed on every smaller ball. -/
theorem firstSourceNormal_termwise_fderiv {I E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : I → E → ℂ) (M : I → ℝ) (hM : Summable M)
    (hn : ∀ i, 0 ≤ M i) (hd : ∀ i, Differentiable ℂ (f i))
    (R s : ℝ) (hs : 0 < s) (hsR : s < R)
    (hb : ∀ i z, ‖z‖ < R → ‖f i z‖ ≤ M i)
    (y : E) (hy : ‖y‖ < s) :
    HasSum (fun i => fderiv ℂ (f i) y) (fderiv ℂ (fun z => ∑' i, f i z) y) := by
  let b := fun i => (2*M i)/(R-s)
  have hbSum : Summable b := (hM.mul_left 2).div_const _
  have hbound (i : I) (z : E) (hz : z ∈ Metric.ball (0 : E) s) :
      ‖fderiv ℂ (f i) z‖ ≤ b i := by
    have hz' : ‖z‖ < s := by simpa using hz
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball (hd i).differentiableOn _ (sub_pos.mpr hsR)
    intro w hw
    have hw' : ‖w-z‖ < R-s := by simpa only [Metric.mem_ball,dist_eq_norm] using hw
    have hwR : ‖w‖ < R := by
      have he := norm_add_le (w-z) z
      rw [sub_add_cancel] at he
      linarith
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hb i w hwR,hb i z (hz'.trans hsR)])
  have hzero : Summable (fun i => f i (0 : E)) :=
    .of_norm_bounded hM (fun i => hb i 0 (by simpa using hs.trans hsR))
  have hderiv := hasFDerivAt_tsum_of_isPreconnected hbSum Metric.isOpen_ball
    (convex_ball (0 : E) s).isPreconnected
    (fun i z _ => (hd i z).hasFDerivAt) hbound
    (by simpa using hs : (0 : E) ∈ Metric.ball 0 s) hzero
    (by simpa using hy : y ∈ Metric.ball 0 s)
  have hds : Summable (fun i => fderiv ℂ (f i) y) :=
    .of_norm_bounded hbSum (fun i => hbound i y (by simpa using hy))
  rw [hderiv.fderiv]
  exact hds.hasSum

end TiltedIsing.Impl.RG
