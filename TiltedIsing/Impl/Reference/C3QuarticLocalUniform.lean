-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Locally uniform volume limits of bounded holomorphic readouts -/

public section

open Filter Metric Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

/-- Eventual common boundedness of holomorphic finite-volume readouts and
pointwise convergence give locally uniform convergence on the half disc.
Cauchy's estimate gives an eventual common Lipschitz bound there. -/
theorem packet7C3_tendstoLocallyUniformlyOn_halfBall_of_bounded
    {ι : Type*} {l : Filter ι} [NeBot l] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    (hBound : ∀ᶠ i in l, DifferentiableOn ℂ (F i) (ball 0 R) ∧
      ∀ z ∈ ball 0 R, ‖F i z‖ ≤ M)
    (hPoint : ∀ z ∈ ball (0 : ℂ) R, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f l (ball (0 : ℂ) (R/2)) := by
  let U := ball (0 : ℂ) (R/2)
  let C := M / (R/4)
  have hC : 0 ≤ C := div_nonneg hM (by positivity)
  have hUR : U ⊆ ball 0 R := ball_subset_ball (half_le_self hR.le)
  have hLip : ∀ᶠ i in l, ∀ x ∈ U, ∀ y ∈ U, dist (F i x) (F i y) ≤ C * dist x y := by
    filter_upwards [hBound] with i hi
    have hDeriv (x : ℂ) (hx : x ∈ U) : ‖deriv (F i) x‖ ≤ C := by
      have hSub : closedBall x (R/4) ⊆ ball 0 R := by
        intro y hy
        have hyx := mem_closedBall.mp hy
        have hx' := mem_ball.mp hx
        exact mem_ball.mpr ((dist_triangle y x 0).trans_lt (by linarith))
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
        (hi.1.diffContOnCl_ball hSub) (fun y hy => hi.2 y (hSub (sphere_subset_closedBall hy)))
    intro x hx y hy
    simp only [dist_eq_norm]
    exact (convex_ball (0 : ℂ) (R/2)).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hi.1.differentiableAt (isOpen_ball.mem_nhds (hUR hz))) hDeriv hy hx
  have hLimLip (x : ℂ) (hx : x ∈ U) (y : ℂ) (hy : y ∈ U) :
      dist (f x) (f y) ≤ C * dist x y :=
    le_of_tendsto ((hPoint x (hUR hx)).dist (hPoint y (hUR hy)))
      (hLip.mono fun i hi => hi x hx y hy)
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  let δ := ε / (3 * (C+1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨ball x δ ∩ U, inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ))
    self_mem_nhdsWithin, ?_⟩
  filter_upwards [hLip, (Metric.tendsto_nhds.mp (hPoint x (hUR hx))) (ε/3) (by positivity)]
    with i hi hix
  intro y hy
  have hyx : dist y x < δ := mem_ball.mp hy.1
  have hδC : C * dist y x < ε/3 := by
    have hSmall : dist y x * (3*(C+1)) < ε :=
      (lt_div_iff₀ (by positivity : 0 < 3*(C+1))).mp hyx
    nlinarith only [hSmall, dist_nonneg (x := y) (y := x)]
  have h₁ := (hLimLip y hy.2 x hx).trans_lt hδC
  have h₂ : dist (f x) (F i x) < ε/3 := by simpa only [dist_comm] using hix
  have h₃ := (hi y hy.2 x hx).trans_lt hδC
  rw [dist_comm (F i y) (F i x)] at h₃
  exact (dist_triangle4 (f y) (f x) (F i x) (F i y)).trans_lt (by linarith)

end TiltedIsing.Impl.Reference
