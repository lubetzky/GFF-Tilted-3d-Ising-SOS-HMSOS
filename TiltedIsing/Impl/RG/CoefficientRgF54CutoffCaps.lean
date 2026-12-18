-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformBounds
public import TiltedIsing.Impl.RG.TorusFirstStepCutoffNonvacuity
public import TiltedIsing.Impl.RG.UniformSimpleZeroBounds
import Mathlib.Tactic

/-! # Common geometric and pressure reserves for cutoff selection -/

public section

namespace TiltedIsing.Impl.RG

/-- The chart used for physical matching and the coordinate chart used by the
 selector contain exactly the same normalized weights, with their
compactness transported through the coordinate map. -/
theorem CoefficientRgCompactLiquidWeightSet.exists_normalizedChart
    (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ (K : Set NormalizedLiquidWeight) (e : W.weights ≃ K), IsCompact K ∧
      ∀ i : W.weights, (e i).val.toLiquidHoneycombWeights = i.val := by
  let coords (i : W.weights) : NormalizedLiquidWeight :=
    ⟨(i.val.a, i.val.b, i.val.c), i.val.a_pos, i.val.b_pos, i.val.c_pos,
      i.val.a_lt, i.val.b_lt, i.val.c_lt, i.val.max_eq_one⟩
  have hweight (i : W.weights) : (coords i).toLiquidHoneycombWeights = i.val := by
    rcases i with ⟨⟨a, b, c, ha, hb, hc, habc, hbac, hcab, hn⟩, _⟩
    rfl
  have hinj : Function.Injective coords := by
    intro i j h
    apply Subtype.ext
    rw [← hweight i, ← hweight j, h]
  refine ⟨Set.range coords, Equiv.ofInjective coords hinj, ?_, hweight⟩
  rw [Subtype.isCompact_iff]
  let eval (u : Fin 3 → ℝ) : ℝ × ℝ × ℝ := (u 0, u 1, u 2)
  have heval : Continuous eval :=
    (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
  have hset : Subtype.val '' Set.range coords = eval '' (coefficientRgLiquidWeightCoordinates '' W.weights) := by
    ext v
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨_, ⟨i.val, i.property, rfl⟩, by simp [coords, eval, coefficientRgLiquidWeightCoordinates]⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨coords ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, by simp [coords, eval, coefficientRgLiquidWeightCoordinates]⟩
  rw [hset]
  exact W.coordinates_compact.image heval

/-- On a compact liquid weight set the geometric cap and all pressure caps
with a bounded exterior cost have one positive lower bound. For the quantitative
first-step selector the cost is `(c * exp 1) * (3 * exp 1 * M)`. For the outer
fat-chart cap the cost is `r * exp 1` times the bound for the exterior chart.
The floor is fixed before the weight or the particular cost below the common
bound is chosen (Step 4 of the proof of Proposition 5.12 [`st:first-parameters`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgF54CutoffCaps_uniform_lowerBound
    (W : CoefficientRgCompactLiquidWeightSet) (E : ℝ) (hE : 0 ≤ E) :
    ∃ d > 0, ∀ w ∈ W.weights,
      d ≤ torusFirstStepSourceCutoffRadius w ∧
      ∀ cost : ℝ, 0 ≤ cost → cost ≤ E →
        d ≤ (freeDimerPressure w / (32 * (cost + 1))) ^ 2 := by
  obtain ⟨p, hp, hpW⟩ := freeDimerPressure_uniform_lowerBound W
  obtain ⟨b, hb, hbW⟩ := firstIntegrationBoundaryScale_uniform_lowerBound W
  have hangle : ∀ v ∈ coefficientRgLiquidWeightCoordinates '' W.weights,
      0 < kasteleynCoordinateAngle₁ v := by
    rintro _ ⟨w, _, rfl⟩
    rw [kasteleynCoordinateAngle₁_coordinates]
    exact (liquidRootAngles_mem_Ioo w).1.1
  obtain ⟨a, ha, haW⟩ := exists_pos_lower_bound_of_isCompact W.coordinates_compact
    (kasteleynCoordinateAngle₁_continuousOn W) hangle
  let geom := min (min (a / 8) (b / 4)) (1 / 2)
  let pressure := (p / (32 * (E + 1))) ^ 2
  have hgeom : 0 < geom := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hpressure : 0 < pressure := by dsimp [pressure]; positivity
  refine ⟨min geom pressure, lt_min hgeom hpressure, fun w hw => ⟨?_, ?_⟩⟩
  · apply (min_le_left geom pressure).trans
    have ha' := (haW _ ⟨w, hw, rfl⟩).trans_eq (kasteleynCoordinateAngle₁_coordinates w)
    unfold geom torusFirstStepSourceCutoffRadius
    exact min_le_min (min_le_min (by linarith) (by linarith [hbW w hw])) le_rfl
  · intro cost hcost hcostE
    apply (min_le_right geom pressure).trans
    unfold pressure
    apply pow_le_pow_left₀ (by positivity)
    exact (div_le_div_of_nonneg_right (hpW w hw) (by positivity)).trans
      (div_le_div_of_nonneg_left (hp.le.trans (hpW w hw)) (by positivity) (by linarith))

end TiltedIsing.Impl.RG
