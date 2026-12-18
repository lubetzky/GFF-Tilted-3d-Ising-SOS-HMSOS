-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Brouwer.PolynomialExtension
public import TiltedIsing.Impl.Brouwer.SphereRetractionDet
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# There is no `C¹` retraction of the closed unit ball onto the unit sphere

A step in the proof of Brouwer's fixed-point theorem, which follows the volume
argument of J. Milnor (Amer. Math. Monthly 85 (1978), 521--524) as simplified by C. A. Rogers
(Amer. Math. Monthly 87 (1980), 525--527).

If `r` were a `C¹` retraction of the closed unit ball `B` onto the unit sphere, then `G = r - id`
satisfies the hypotheses of `TiltedIsing.Impl.Brouwer.integral_det_one_add_eq_measure` (the segment
from `x` to `r x` stays in the convex set `B`), so the integral of `det (Dr)` over `B` equals the
volume of `B`. But `‖r‖ = 1` forces `det (Dr) = 0` by
`TiltedIsing.Impl.Brouwer.det_fderivWithin_eq_zero_of_norm_eq_one`, whence the volume of `B` is `0`,
which is absurd.
-/

@[expose] public section

namespace TiltedIsing.Impl.Brouwer

open Metric Set MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **No smooth retraction** (Milnor, Rogers).  There is no map `r` of class `C¹` on the closed unit
ball `B` of a finite-dimensional real inner product space with `‖r x‖ = 1` for all `x ∈ B` and
`r x = x` on the unit sphere. -/
theorem not_exists_contDiffOn_retraction :
    ¬ ∃ r : V → V, ContDiffOn ℝ 1 r (closedBall (0 : V) 1) ∧
      (∀ x ∈ closedBall (0 : V) 1, ‖r x‖ = 1) ∧ ∀ x ∈ sphere (0 : V) 1, r x = x := by
  rintro ⟨r, hr, hn, hid⟩
  let μ : Measure V := (Module.finBasis ℝ V).addHaar
  have hB : Convex ℝ (closedBall (0 : V) 1) := convex_closedBall 0 1
  have hint : (interior (closedBall (0 : V) 1)).Nonempty :=
    ⟨0, by rw [interior_closedBall 0 one_ne_zero]; exact mem_ball_self one_pos⟩
  have hU : UniqueDiffOn ℝ (closedBall (0 : V) 1) := uniqueDiffOn_convex hB hint
  have hdiff : DifferentiableOn ℝ r (closedBall (0 : V) 1) := hr.differentiableOn one_ne_zero
  have key := integral_det_one_add_eq_measure (V := V) μ
    (G := fun x => r x - x)
    (G' := fun x => fderivWithin ℝ r (closedBall (0 : V) 1) x - 1)
    (fun x hx => ((hdiff x hx).hasFDerivWithinAt).sub (hasFDerivWithinAt_id x _))
    ((hr.continuousOn_fderivWithin hU le_rfl).sub continuousOn_const)
    (fun z hz => by simp [hid z (mem_sphere_zero_iff_norm.2 hz)])
    (fun x hx t ht => by
      have hrx : r x ∈ closedBall (0 : V) 1 := by simp [hn x hx]
      have h := hB hx hrx (sub_nonneg.2 ht.2) ht.1 (by ring)
      rw [mem_closedBall_zero_iff] at h
      convert h using 2
      simp only [smul_sub, sub_smul, one_smul]
      abel)
  have h0 : ∫ x in closedBall (0 : V) 1,
      ((1 : V →L[ℝ] V) + (fderivWithin ℝ r (closedBall (0 : V) 1) x - 1)).det ∂μ = 0 := by
    rw [setIntegral_congr_fun measurableSet_closedBall (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      simp only [add_sub_cancel]
      exact det_fderivWithin_eq_zero_of_norm_eq_one hx (hU x hx) (hdiff x hx) hn
  rw [h0] at key
  have hfin : μ (closedBall (0 : V) 1) ≠ ⊤ := (isCompact_closedBall (0 : V) 1).measure_lt_top.ne
  have hpos := measure_closedBall_pos μ (0 : V) one_pos
  exact hpos.ne' ((ENNReal.toReal_eq_zero_iff _).1 key.symm |>.resolve_right hfin)

end TiltedIsing.Impl.Brouwer
