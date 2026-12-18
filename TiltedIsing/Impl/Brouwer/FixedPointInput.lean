-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.BrouwerFixedPoint
public import TiltedIsing.Impl.Brouwer.BrouwerBall
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Brouwer's fixed-point theorem for compact convex sets

A step in the proof of Brouwer's fixed-point theorem, which follows the volume
argument of J. Milnor (Amer. Math. Monthly 85 (1978), 521--524) as simplified by C. A. Rogers
(Amer. Math. Monthly 87 (1980), 525--527).

For a compact convex set `K` in a finite-dimensional real inner product space contained in the ball
of radius `R`, a continuous self-map `f` of `K` yields the self-map `y ↦ R⁻¹ • f (P (R • y))` of the
closed unit ball, where `P` is the metric projection onto `K`
(`TiltedIsing.Impl.Brouwer.exists_lipschitzWith_one_retraction`); a fixed point of this map is
a fixed point of `f`, by `TiltedIsing.Impl.Brouwer.exists_fixedPoint_closedBall`. A general
finite-dimensional real normed space is transported to a Euclidean space by `toEuclidean`. The
project statement is `TiltedIsing.Impl.RG.BrouwerFixedPointInput`, discharged here as
`TiltedIsing.Impl.Brouwer.brouwerFixedPointInput_holds`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Brouwer

open Metric Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Brouwer's fixed-point theorem** for a nonempty compact convex subset of a finite-dimensional
real inner product space. -/
theorem exists_fixedPoint_of_isCompact_of_convex {K : Set V} {f : V → V} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hne : K.Nonempty) (hf : ContinuousOn f K) (hmaps : MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : V)
  set R := max R₀ 1 with hR
  have hR1 : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKR : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx => by
    have := hR₀ hx
    rw [mem_closedBall_zero_iff] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨P, hP1, hPK, hPid⟩ := exists_lipschitzWith_one_retraction hne hK hconv
  set g : V → V := fun y => R⁻¹ • f (P (R • y)) with hg
  have hgc : Continuous g :=
    continuous_const.smul (hf.comp_continuous (hP1.continuous.comp (continuous_const.smul
      continuous_id)) fun x => hPK _)
  obtain ⟨y, hy, hgy⟩ := exists_fixedPoint_closedBall hgc.continuousOn (fun y _ => by
    rw [mem_closedBall_zero_iff, hg, norm_smul, norm_inv, Real.norm_of_nonneg hR1.le,
      inv_mul_le_iff₀ hR1, mul_one]
    exact hKR _ (hmaps (hPK _)))
  have h1 : f (P (R • y)) = R • y := by
    have := congrArg (fun z => R • z) hgy
    simpa [hg, smul_smul, mul_inv_cancel₀ hR1.ne'] using this
  have h2 : R • y ∈ K := h1 ▸ hmaps (hPK _)
  refine ⟨R • y, h2, ?_⟩
  have h3 := hPid _ h2
  rw [h3] at h1
  exact h1

/-- **Brouwer's fixed-point theorem**: every continuous self-map of a nonempty compact
convex subset of a finite-dimensional real normed space has a fixed point. -/
theorem brouwerFixedPointInput_holds : TiltedIsing.Impl.RG.BrouwerFixedPointInput := by
  intro E _ _ _ K f hK hconv hne hcont hmaps
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  have hK' : IsCompact (T '' K) := hK.image T.continuous
  have hconv' : Convex ℝ (T '' K) :=
    hconv.linear_image (T.toContinuousLinearMap.toLinearMap)
  have hmem : ∀ y ∈ T '' K, T.symm y ∈ K := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := exists_fixedPoint_of_isCompact_of_convex
    (f := fun y => T (f (T.symm y))) hK' hconv' (hne.image T)
    (T.continuous.comp_continuousOn (hcont.comp T.symm.continuousOn hmem))
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨f x, hmaps hx, by simp⟩)
  refine ⟨x, hx, T.injective ?_⟩
  simpa using hy

end TiltedIsing.Impl.Brouwer
