/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Modifications copyright (c) 2026 Benoît Laslier and Eyal Lubetzky.
Released under Apache 2.0 license as described in the files LICENSE of the source repositories.
The Schwartz density argument is ported from
https://github.com/amelieloher/hoermander-rothschild-stein @ f589d78,
Hormander/A/Scale/Weighted.lean (`denseRange_schwartzToSobolev`; Apache-2.0).
The evaluation-continuity argument follows
https://github.com/TauCetiProject/TauCeti @ b31dc62b,
TauCeti/Analysis/Sobolev/BesselPotential/Inclusion.lean and Distribution.lean (Apache-2.0);
compare the quantitative bound `Hormander.A.abs_pairing_le` in Hormander/A/Scale/Duality.lean.
Adapted to the pinned Mathlib and modified for this formalization.
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import Mathlib.Topology.Sequences

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped SchwartzMap

namespace TiltedIsing.V2

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Evaluation at a Schwartz function is continuous on `H^r`: factor the pairing through the
pinned library's continuous maps on the `L²` coordinates of `H^r` (the route of TauCeti
`BesselPotential/Inclusion.lean` and `Distribution.lean`). -/
theorem continuous_besselPotential_toDistr_apply (r : ℝ) (Φ : 𝓢(Plane, ℂ)) :
    Continuous fun v : BesselPotentialSpace Plane ℂ r 2 ↦ v.toDistr Φ := by
  let T := BesselPotentialSpace.toLpₗᵢ Plane ℂ r 2
  let I := Lp.toTemperedDistributionCLM ℂ (volume : Measure Plane) 2
  let B := TemperedDistribution.besselPotential Plane ℂ (-r)
  have hEval : Continuous fun u : 𝓢'(Plane, ℂ) ↦ u Φ := continuous_eval_const Φ
  apply (hEval.comp (B.continuous.comp (I.continuous.comp T.continuous))).congr
  intro v
  simp only [Function.comp_apply, T, BesselPotentialSpace.toLpₗᵢ_apply, I,
    Lp.toTemperedDistributionCLM_apply, B, BesselPotentialSpace.besselPotential_neg_toLp_eq]

/-- Sequential form of `Hormander.A.denseRange_schwartzToSobolev`. Transport an `L²`
Schwartz approximation by the inverse Bessel operator. -/
theorem exists_schwartz_tendsto_besselPotential (r : ℝ)
    (v : BesselPotentialSpace Plane ℂ r 2) :
    ∃ f : ℕ → 𝓢(Plane, ℂ), ∃ b : ℕ → BesselPotentialSpace Plane ℂ r 2,
      (∀ n, (b n).toDistr = (f n : 𝓢'(Plane, ℂ))) ∧ Tendsto b atTop (𝓝 v) := by
  let T := BesselPotentialSpace.toLpₗᵢ Plane ℂ r 2
  have hd := SchwartzMap.denseRange_toLpCLM (E := Plane) (F := ℂ)
    (p := 2) (μ := volume) ENNReal.ofNat_ne_top
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp (hd v.toLp)
  choose g hg using ha
  let M := SchwartzMap.fourierMultiplierCLM ℂ (fun x : Plane ↦
    ((1 + ‖x‖ ^ 2) ^ (-r / 2) : ℝ))
  refine ⟨fun n ↦ M (g n), fun n ↦ T.symm (a n), fun n ↦ ?_, ?_⟩
  · simp only [T, BesselPotentialSpace.toLpₗᵢ_symm_apply, ← hg n]
    change TemperedDistribution.besselPotential Plane ℂ (-r)
      ((g n : Lp ℂ 2 (volume : Measure Plane)) : 𝓢'(Plane, ℂ)) = _
    rw [TemperedDistribution.besselPotential, Lp.toTemperedDistribution_toLp_eq,
      TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq (by fun_prop)]
    congr 1
    exact SchwartzMap.fourierMultiplierCLM_ofReal ℂ
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow Plane (-r / 2)) (g n)
  · have hlim' : Tendsto a atTop (𝓝 (T v)) := by
      simpa only [T, BesselPotentialSpace.toLpₗᵢ_apply] using hlim
    simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
      (T.symm.continuous.tendsto (T v)).comp hlim'

end TiltedIsing.V2
