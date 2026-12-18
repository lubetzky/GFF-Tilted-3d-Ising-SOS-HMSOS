-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Brouwer.NoRetraction
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A smooth fixed-point free self-map of the ball gives a smooth retraction

The ray retraction of the project's proof of Brouwer's fixed-point theorem, which
follows the volume argument of J. Milnor (Amer. Math. Monthly 85 (1978), 521--524) as simplified
by C. A. Rogers (Amer. Math. Monthly 87 (1980), 525--527).

Let `p` be a `C¹` self-map of the closed unit ball `B` with `p x ≠ x` for all `x ∈ B`.  Following
Milnor and Rogers, the ray from `p x` through `x` leaves `B` at `r x = x + s x • (x - p x)`, where
`s x ≥ 0` is the larger root of the quadratic `s ↦ ‖x + s • (x - p x)‖ ^ 2 - 1`.  The discriminant
of this quadratic is positive on `B`, so `s` and `r` are `C¹` on `B`; moreover `s x = 0` when
`‖x‖ = 1`.  Thus `r` is a `C¹` retraction of `B` onto the sphere, contradicting
`TiltedIsing.Impl.Brouwer.not_exists_contDiffOn_retraction`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Brouwer

open Metric Set

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The discriminant of the quadratic `s ↦ ‖x + s • (x - p)‖ ^ 2 - 1`, divided by `4`. -/
noncomputable def rayDisc (x p : V) : ℝ := ⟪x, x - p⟫_ℝ ^ 2 + ‖x - p‖ ^ 2 * (1 - ‖x‖ ^ 2)

/-- The larger root of the quadratic `s ↦ ‖x + s • (x - p)‖ ^ 2 - 1`. -/
noncomputable def rayParam (x p : V) : ℝ :=
  (-⟪x, x - p⟫_ℝ + √(rayDisc x p)) / ‖x - p‖ ^ 2

omit [InnerProductSpace ℝ V] in
theorem norm_sub_sq_pos {x p : V} (hne : p ≠ x) : 0 < ‖x - p‖ ^ 2 :=
  pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hne.symm)) 2

/-- If `x` lies on the unit sphere, `‖p‖ ≤ 1` and `p ≠ x`, then `⟪x, x - p⟫ > 0`. -/
theorem inner_sub_pos_of_norm_eq_one {x p : V} (hx : ‖x‖ = 1) (hp : ‖p‖ ≤ 1) (hne : p ≠ x) :
    0 < ⟪x, x - p⟫_ℝ := by
  have h1 : ⟪x, x - p⟫_ℝ = ‖x‖ ^ 2 - ⟪x, p⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have h2 : ‖x - p‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, p⟫_ℝ + ‖p‖ ^ 2 := norm_sub_sq_real x p
  have h3 := norm_sub_sq_pos hne
  nlinarith [norm_nonneg p]

theorem rayDisc_pos {x p : V} (hx : ‖x‖ ≤ 1) (hp : ‖p‖ ≤ 1) (hne : p ≠ x) : 0 < rayDisc x p := by
  have ha := norm_sub_sq_pos hne
  rcases hx.lt_or_eq with hx | hx
  · have : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ha this)
  · have hu := inner_sub_pos_of_norm_eq_one hx hp hne
    simp only [rayDisc, hx]
    nlinarith

theorem norm_add_rayParam_smul {x p : V} (hx : ‖x‖ ≤ 1) (hp : ‖p‖ ≤ 1) (hne : p ≠ x) :
    ‖x + rayParam x p • (x - p)‖ = 1 := by
  have ha := norm_sub_sq_pos hne
  have hD := rayDisc_pos hx hp hne
  have hq := Real.sq_sqrt hD.le
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, norm_add_sq_real, inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [rayParam]
  rw [rayDisc] at hq ⊢
  generalize ‖x - p‖ ^ 2 = a at ha hq ⊢
  generalize ⟪x, x - p⟫_ℝ = u at hq ⊢
  generalize √(u ^ 2 + a * (1 - ‖x‖ ^ 2)) = q at hq ⊢
  field_simp
  nlinarith

theorem rayParam_eq_zero_of_norm_eq_one {x p : V} (hx : ‖x‖ = 1) (hp : ‖p‖ ≤ 1) (hne : p ≠ x) :
    rayParam x p = 0 := by
  have hu := inner_sub_pos_of_norm_eq_one hx hp hne
  have : √(rayDisc x p) = ⟪x, x - p⟫_ℝ := by
    simp only [rayDisc, hx]
    simp [Real.sqrt_sq hu.le]
  simp [rayParam, this]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **No smooth fixed-point free self-map of the ball** (Milnor, Rogers).  There is no map `p` of
class `C¹` on the closed unit ball `B` of a finite-dimensional real inner product space with
`‖p x‖ ≤ 1` and `p x ≠ x` for all `x ∈ B`. -/
theorem false_of_contDiffOn_norm_le_one_of_ne {p : V → V}
    (hp : ContDiffOn ℝ 1 p (closedBall (0 : V) 1)) (hn : ∀ x ∈ closedBall (0 : V) 1, ‖p x‖ ≤ 1)
    (hne : ∀ x ∈ closedBall (0 : V) 1, p x ≠ x) : False := by
  have hB : ∀ x ∈ closedBall (0 : V) 1, ‖x‖ ≤ 1 := fun x hx => by simpa using hx
  have hw : ContDiffOn ℝ 1 (fun x => x - p x) (closedBall (0 : V) 1) := contDiffOn_id.sub hp
  have hu : ContDiffOn ℝ 1 (fun x => ⟪x, x - p x⟫_ℝ) (closedBall (0 : V) 1) :=
    contDiffOn_id.inner ℝ hw
  have ha : ContDiffOn ℝ 1 (fun x => ‖x - p x‖ ^ 2) (closedBall (0 : V) 1) := hw.norm_sq ℝ
  have hD : ContDiffOn ℝ 1 (fun x => rayDisc x (p x)) (closedBall (0 : V) 1) :=
    (hu.pow 2).add (ha.mul (contDiffOn_const.sub (contDiffOn_id.norm_sq ℝ)))
  have hs : ContDiffOn ℝ 1 (fun x => rayParam x (p x)) (closedBall (0 : V) 1) :=
    (hu.neg.add (hD.sqrt fun x hx => (rayDisc_pos (hB x hx) (hn x hx) (hne x hx)).ne')).div ha
      fun x hx => (norm_sub_sq_pos (hne x hx)).ne'
  refine not_exists_contDiffOn_retraction ⟨fun x => x + rayParam x (p x) • (x - p x),
    contDiffOn_id.add (hs.smul hw), fun x hx => norm_add_rayParam_smul (hB x hx) (hn x hx)
      (hne x hx), fun x hx => ?_⟩
  have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have hxB : x ∈ closedBall (0 : V) 1 := sphere_subset_closedBall hx
  simp [rayParam_eq_zero_of_norm_eq_one hx1 (hn x hxB) (hne x hxB)]

end TiltedIsing.Impl.Brouwer
