-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.LinearAlgebra.Determinant

/-!
# The derivative of a sphere-valued map is singular

The algebraic core of the project's proof of Brouwer's fixed-point theorem, which
follows the volume argument of J. Milnor (Amer. Math. Monthly 85 (1978), 521--524) as simplified
by C. A. Rogers (Amer. Math. Monthly 87 (1980), 525--527).

If a map `r` of a finite-dimensional real inner product space has `‖r y‖ = 1` on a set `s` and is
differentiable within `s` at a point `x ∈ s` at which `s` has unique differentials, then differentiating
`‖r‖ ^ 2 = 1` shows that the range of the derivative is orthogonal to `r x ≠ 0`; hence the
derivative is not surjective and its determinant vanishes.  The determinant statement for
non-surjective endomorphisms is `det_eq_zero_of_not_surjective`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Brouwer

open scoped InnerProductSpace

/-- A non-surjective continuous linear endomorphism of a finite-dimensional space has determinant
zero. -/
theorem det_eq_zero_of_not_surjective {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] [TopologicalSpace E] (A : E →L[𝕜] E)
    (h : ¬ Function.Surjective A) : A.det = 0 := by
  by_contra hdet
  have hker : LinearMap.ker (A : E →ₗ[𝕜] E) = ⊥ := by
    by_contra hne
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hne)
  exact h (LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 hker))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- If `‖r y‖ = 1` on `s` and `r` has derivative `r'` within `s` at a point `x ∈ s` with unique
differentials, then `r'` is singular. -/
theorem det_eq_zero_of_hasFDerivWithinAt_norm_eq_one {r : V → V} {r' : V →L[ℝ] V} {s : Set V}
    {x : V} (hx : x ∈ s) (hu : UniqueDiffWithinAt ℝ s x) (hr : HasFDerivWithinAt r r' s x)
    (hn : ∀ y ∈ s, ‖r y‖ = 1) : r'.det = 0 := by
  have h1 := hr.norm_sq
  have h2 : HasFDerivWithinAt (fun y => ‖r y‖ ^ 2) (0 : V →L[ℝ] ℝ) s x :=
    (hasFDerivWithinAt_const (1 : ℝ) x s).congr (fun y hy => by simp [hn y hy])
      (by simp [hn x hx])
  have h3 := hu.eq h1 h2
  refine det_eq_zero_of_not_surjective r' fun hsurj => ?_
  obtain ⟨v, hv⟩ := hsurj (r x)
  have h4 := congrArg (fun L => L v) h3
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    zero_apply, hv] at h4
  have h5 : ⟪r x, r x⟫_ℝ = 0 := by simpa using h4
  rw [real_inner_self_eq_norm_sq, hn x hx] at h5
  norm_num at h5

/-- Version with `fderivWithin`: if `‖r y‖ = 1` on `s` and `r` is differentiable within `s` at a
point `x ∈ s` with unique differentials, then `fderivWithin ℝ r s x` is singular. -/
theorem det_fderivWithin_eq_zero_of_norm_eq_one {r : V → V} {s : Set V} {x : V} (hx : x ∈ s)
    (hu : UniqueDiffWithinAt ℝ s x) (hr : DifferentiableWithinAt ℝ r s x)
    (hn : ∀ y ∈ s, ‖r y‖ = 1) : (fderivWithin ℝ r s x).det = 0 :=
  det_eq_zero_of_hasFDerivWithinAt_norm_eq_one hx hu hr.hasFDerivWithinAt hn

end TiltedIsing.Impl.Brouwer
