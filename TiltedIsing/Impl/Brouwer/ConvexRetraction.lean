-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Nearest-point retraction onto a compact convex set

A step in the proof of Brouwer's fixed-point theorem, which follows the volume
argument of J. Milnor (Amer. Math. Monthly 85 (1978), 521--524) as simplified by C. A. Rogers
(Amer. Math. Monthly 87 (1980), 525--527). This module only produces the 1-Lipschitz retraction
of a real inner product space onto a nonempty compact convex subset, used to reduce the
fixed-point property of compact convex sets to that of the closed unit ball.

The retraction is the metric projection: Mathlib has the minimizer
(`exists_norm_eq_iInf_of_complete_convex`) and its variational characterization
(`norm_eq_iInf_iff_real_inner_le_zero`), but no packaged projection onto a convex set at this pin.
-/

@[expose] public section

namespace TiltedIsing.Impl.Brouwer

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The metric projection onto a nonempty compact convex subset `K` of a real inner product space
is a 1-Lipschitz retraction onto `K`. -/
theorem exists_lipschitzWith_one_retraction {K : Set V} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : Convex ℝ K) :
    ∃ P : V → V, LipschitzWith 1 P ∧ (∀ x, P x ∈ K) ∧ ∀ x ∈ K, P x = x := by
  choose P hPK hPmin using exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hconv
  have hP : ∀ u, ∀ w ∈ K, ⟪u - P u, w - P u⟫_ℝ ≤ 0 := fun u =>
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hPK u)).1 (hPmin u)
  refine ⟨P, ?_, hPK, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have h1 := hP u (P v) (hPK v)
    have h2 := hP v (P u) (hPK u)
    have key : ‖P u - P v‖ ^ 2 ≤ ‖u - v‖ * ‖P u - P v‖ := by
      have e : ⟪u - v, P u - P v⟫_ℝ - ‖P u - P v‖ ^ 2 =
          -(⟪u - P u, P v - P u⟫_ℝ + ⟪v - P v, P u - P v⟫_ℝ) := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_comm (P u) (P v)]
        ring
      calc ‖P u - P v‖ ^ 2 ≤ ⟪u - v, P u - P v⟫_ℝ := by linarith
        _ ≤ ‖u - v‖ * ‖P u - P v‖ := real_inner_le_norm _ _
    rcases (norm_nonneg (P u - P v)).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · nlinarith
  · intro x hx
    have h := real_inner_self_nonpos.1 (hP x x hx)
    exact (sub_eq_zero.1 h).symm

end TiltedIsing.Impl.Brouwer
