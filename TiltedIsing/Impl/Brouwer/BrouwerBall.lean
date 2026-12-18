-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Brouwer.RayRetraction
public import TiltedIsing.Impl.Brouwer.ConvexRetraction
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Brouwer's fixed-point theorem for the closed unit ball

A step in the proof of Brouwer's fixed-point theorem, which follows the volume
argument of J. Milnor (Amer. Math. Monthly 85 (1978), 521--524) as simplified by C. A. Rogers
(Amer. Math. Monthly 87 (1980), 525--527).

Let `g` be a continuous self-map of the closed unit ball `B` of a finite-dimensional real inner
product space without fixed points. Composing with the metric projection onto `B`
(`TiltedIsing.Impl.Brouwer.exists_lipschitzWith_one_retraction`) gives a uniformly continuous map
`V → V`, which Mathlib approximates uniformly by a smooth map
(`UniformContinuous.exists_contDiff_dist_le`). After rescaling by a factor `(1 + δ)⁻¹` the
approximation maps `V` into `B` and still has no fixed point in `B`, contradicting
`TiltedIsing.Impl.Brouwer.false_of_contDiffOn_norm_le_one_of_ne`. The argument is dimension free;
in particular the case of the zero space is not treated separately.
-/

@[expose] public section

namespace TiltedIsing.Impl.Brouwer

open Metric Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
/-- If `g` is continuous on a compact set `K` and `P` is a Lipschitz map into `K`, then `g ∘ P` is
uniformly continuous. -/
theorem uniformContinuous_comp_of_lipschitz {g P : V → V} {K : Set V} (hK : IsCompact K)
    (hg : ContinuousOn g K) (hP : LipschitzWith 1 P) (hPK : ∀ x, P x ∈ K) :
    UniformContinuous (g ∘ P) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hg) ε hε
  refine ⟨δ, hδ, fun a b hab => h _ (hPK a) _ (hPK b) ((hP.dist_le_mul a b).trans_lt ?_)⟩
  simpa using hab

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **Brouwer's fixed-point theorem for the closed unit ball** (Milnor, Rogers).  Every continuous
self-map of the closed unit ball of a finite-dimensional real inner product space has a fixed
point. -/
theorem exists_fixedPoint_closedBall {g : V → V} (hg : ContinuousOn g (closedBall (0 : V) 1))
    (hmaps : MapsTo g (closedBall (0 : V) 1) (closedBall (0 : V) 1)) :
    ∃ x ∈ closedBall (0 : V) 1, g x = x := by
  by_contra hno
  push Not at hno
  have hBc : IsCompact (closedBall (0 : V) 1) := isCompact_closedBall 0 1
  have hB0 : (closedBall (0 : V) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨P, hP1, hPB, hPid⟩ :=
    exists_lipschitzWith_one_retraction hB0 hBc (convex_closedBall (0 : V) 1)
  have hh := uniformContinuous_comp_of_lipschitz hBc hg hP1 hPB
  obtain ⟨x₀, hx₀, hmin⟩ := hBc.exists_isMinOn hB0 (hg.sub continuousOn_id).norm
  have hm : 0 < ‖g x₀ - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 (hno x₀ hx₀))
  have hmle : ∀ x ∈ closedBall (0 : V) 1, ‖g x₀ - x₀‖ ≤ ‖g x - x‖ := fun x hx => hmin hx
  set m := ‖g x₀ - x₀‖ with hmdef
  obtain ⟨q, hq, hqh⟩ := hh.exists_contDiff_dist_le (show 0 < m / 4 by positivity)
  set δ := m / 4 with hδdef
  have hδ : 0 < δ := by positivity
  have hqg : ∀ x ∈ closedBall (0 : V) 1, ‖q x - g x‖ < δ := fun x hx => by
    have := hqh x
    simpa [dist_eq_norm, hPid x hx] using this
  have hqn : ∀ x ∈ closedBall (0 : V) 1, ‖q x‖ ≤ 1 + δ := fun x hx => by
    have h1 : ‖g x‖ ≤ 1 := by simpa using hmaps hx
    calc ‖q x‖ = ‖(q x - g x) + g x‖ := by rw [sub_add_cancel]
      _ ≤ ‖q x - g x‖ + ‖g x‖ := norm_add_le _ _
      _ ≤ 1 + δ := by linarith [hqg x hx]
  have hc : (1 + δ)⁻¹ * (1 + δ) = 1 := inv_mul_cancel₀ (by linarith)
  have hc0 : 0 ≤ (1 + δ)⁻¹ := by positivity
  refine false_of_contDiffOn_norm_le_one_of_ne (p := fun x => (1 + δ)⁻¹ • q x)
    (contDiff_const.smul (hq.of_le (by exact_mod_cast le_top))).contDiffOn
    (fun x hx => ?_) (fun x hx hxeq => ?_)
  · rw [norm_smul, Real.norm_of_nonneg hc0]
    calc (1 + δ)⁻¹ * ‖q x‖ ≤ (1 + δ)⁻¹ * (1 + δ) := by gcongr; exact hqn x hx
      _ = 1 := hc
  · have h1 : q x - x = (1 - (1 + δ)⁻¹) • q x := by
      rw [sub_smul, one_smul]
      rw [hxeq]
    have h2 : ‖q x - x‖ ≤ δ := by
      rw [h1, norm_smul, Real.norm_of_nonneg (by nlinarith)]
      calc (1 - (1 + δ)⁻¹) * ‖q x‖ ≤ (1 - (1 + δ)⁻¹) * (1 + δ) := by
            gcongr
            · nlinarith
            · exact hqn x hx
        _ = δ := by nlinarith
    have h3 : ‖g x - x‖ ≤ ‖g x - q x‖ + ‖q x - x‖ := by
      calc ‖g x - x‖ = ‖(g x - q x) + (q x - x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have h4 : ‖g x - q x‖ = ‖q x - g x‖ := norm_sub_rev _ _
    linarith [hqg x hx, hmle x hx]

end TiltedIsing.Impl.Brouwer
