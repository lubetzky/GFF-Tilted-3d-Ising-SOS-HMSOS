-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorUniformLogWeights
public import TiltedIsing.Impl.RG.HmsosLeafCompactWeights
import TiltedIsing.Impl.Transfer.FreeWeightsLiquid
import TiltedIsing.Impl.RG.CoefficientRgSectorCommonLimit
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-! # Compact convex neighborhoods in the liquid pressure coordinates -/

public section

namespace TiltedIsing.Impl.RG

open Filter Lozenge Set Topology Transfer

/-- The pressure gauge fixes a unique max-normalized representative.
Consequently a chart weight at the log coordinates of a tuned member
agrees with the tuned member (Lemma 5.43 [`lem:pressure-equal-density`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgLogLiquidCoordinates_injective :
    Function.Injective coefficientRgLogLiquidCoordinates := by
  intro w v h
  have hb := congrArg (fun u : ℝ × ℝ => Real.exp u.1) h
  have hc := congrArg (fun u : ℝ × ℝ => Real.exp u.2) h
  simp only [coefficientRgLogLiquidCoordinates, Real.exp_log (div_pos w.b_pos w.a_pos),
    Real.exp_log (div_pos v.b_pos v.a_pos)] at hb
  simp only [coefficientRgLogLiquidCoordinates, Real.exp_log (div_pos w.c_pos w.a_pos),
    Real.exp_log (div_pos v.c_pos v.a_pos)] at hc
  have gauge (W : LiquidHoneycombWeights) :
      max 1 (max (W.b / W.a) (W.c / W.a)) = 1 / W.a := by
    calc
      _ = max (W.a / W.a) (max (W.b / W.a) (W.c / W.a)) := by rw [div_self W.a_pos.ne']
      _ = _ := by
        rw [max_div_div_right W.a_pos.le W.b W.c,
          max_div_div_right W.a_pos.le W.a (max W.b W.c), W.max_eq_one]
  have ha : w.a = v.a := by
    have he : 1 / w.a = 1 / v.a := by
      rw [← gauge w, ← gauge v, hb, hc]
    exact inv_inj.mp (by simpa only [one_div] using he)
  rw [← ha] at hb hc
  have hb' := (div_left_inj' w.a_pos.ne').mp hb
  have hc' := (div_left_inj' w.a_pos.ne').mp hc
  cases w
  cases v
  simp_all

/-- A common closed-ball radius works in the pressure coordinates for
all free weights of a compact density set. Each ball is compact and
convex and consists of liquid weights (Lemma 5.43 [`lem:pressure-equal-density`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgFreeLogWeights_uniform_liquidNeighborhood
    (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ ∈ K,
      let U := Metric.closedBall
        (coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)) r
      IsCompact U ∧ Convex ℝ U ∧
        ∀ u ∈ U, ∃ w : LiquidHoneycombWeights, coefficientRgLogLiquidCoordinates w = u := by
  let f := fun ρ => coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)
  have hc : Continuous f := continuous_coefficientRgFreeLogWeights
  have himage : f '' K ⊆ coefficientRgLiquidLogDomain := by
    rintro _ ⟨ρ, _, rfl⟩
    let w := coefficientRgOrientedFreeWeights ρ
    change 1 < Real.exp (Real.log (w.b / w.a)) + Real.exp (Real.log (w.c / w.a)) ∧
      Real.exp (Real.log (w.b / w.a)) < 1 + Real.exp (Real.log (w.c / w.a)) ∧
      Real.exp (Real.log (w.c / w.a)) < 1 + Real.exp (Real.log (w.b / w.a))
    rw [Real.exp_log (div_pos w.b_pos w.a_pos), Real.exp_log (div_pos w.c_pos w.a_pos),
      ← add_div, ← div_self w.a_pos.ne', ← add_div, ← add_div]
    exact ⟨div_lt_div_of_pos_right w.a_lt w.a_pos, div_lt_div_of_pos_right w.b_lt w.a_pos,
      div_lt_div_of_pos_right w.c_lt w.a_pos⟩
  obtain ⟨r, hr, hsub⟩ := (hK.image hc).exists_cthickening_subset_open
    isOpen_coefficientRgLiquidLogDomain himage
  refine ⟨r, hr, fun ρ hρ => ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩⟩
  intro u hu
  exact coefficientRg_exists_weights_of_mem_liquidLogDomain u
    (hsub (Metric.closedBall_subset_cthickening (mem_image_of_mem f hρ) r hu))

/-- The same positive budget works for every sequence converging to a
density in the compact set. The tuned weights eventually lie in the
compact convex pressure neighborhood centered at the free weights of
that density (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgTunedLogWeights_eventually_in_liquidNeighborhood
    (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ r d₀ : ℝ, 0 < r ∧ 0 < d₀ ∧ ∀ ρ₀ ∈ K,
      let z := coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ₀)
      let U := Metric.closedBall z r
      IsCompact U ∧ Convex ℝ U ∧
      (∀ u ∈ U, ∃ w : LiquidHoneycombWeights, coefficientRgLogLiquidCoordinates w = u) ∧
      ∀ {ι : Type} {l : Filter ι} {ρ : ι → OpenDensitySimplex},
        Tendsto ρ l (𝓝 ρ₀) → ∀ w : ι → LiquidHoneycombWeights,
        (∀ᶠ k in l, coefficientRgLiquidWeightRatioDistance (w k) (ρ k) ≤ d₀) →
          ∀ᶠ k in l, coefficientRgLogLiquidCoordinates (w k) ∈ U := by
  obtain ⟨r, hr, hU⟩ := coefficientRgFreeLogWeights_uniform_liquidNeighborhood K hK
  obtain ⟨m, hm, hbudget⟩ := coefficientRgTunedLogWeightBudget_of_isCompact K hK
  let d₀ := min m (m * (r / 4))
  refine ⟨r, d₀, hr, lt_min hm (by positivity), ?_⟩
  intro ρ₀ hρ₀ z U
  obtain ⟨hcompact, hconvex, hliquid⟩ := hU ρ₀ hρ₀
  refine ⟨hcompact, hconvex, hliquid, ?_⟩
  intro ι l ρ hρ w hw
  have hdm : d₀ ≤ m := min_le_left _ _
  have hsmall : 2 * (d₀ / m) < r := by
    have hd : d₀ / m ≤ r / 4 := (div_le_iff₀ hm).mpr (by
      rw [mul_comm]
      exact min_le_right _ _)
    linarith
  exact coefficientRgTunedLogWeights_eventually_mem_of_budget hsmall Metric.ball_subset_closedBall
    (continuous_coefficientRgFreeLogWeights.continuousAt.tendsto.comp hρ)
    (hbudget hρ₀ hρ w d₀ hdm hw)

/-- The exact count densities converge in the open simplex, so they
can be used directly in its compact-uniform pressure neighborhood
(the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgDiagonalOpenDensity_tendsto
    {n Θ₁ Θ₂ : ℕ+ → ℕ+} {θ₁ θ₂ : ℝ} (h₁ : 0 < θ₁) (h₂ : 0 < θ₂)
    (h : CoefficientRgWindingsConverge n Θ₁ Θ₂ θ₁ θ₂) :
    let ρ (k : ℕ+) := coefficientRgOpenDensityOfSlopes
      (((Θ₁ k : ℕ) : ℝ) / (n k : ℕ)) (((Θ₂ k : ℕ) : ℝ) / (n k : ℕ))
      ⟨div_pos (by exact_mod_cast (Θ₁ k).pos) (by exact_mod_cast (n k).pos),
       div_pos (by exact_mod_cast (Θ₂ k).pos) (by exact_mod_cast (n k).pos)⟩
    Tendsto ρ atTop (𝓝 (coefficientRgOpenDensityOfSlopes θ₁ θ₂ ⟨h₁, h₂⟩)) := by
  intro ρ
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun k => coefficientRgDensity _ _ i) _ (𝓝 (coefficientRgDensity θ₁ θ₂ i))
  simpa only [coefficientRgDiagonalCount_div_volume] using
    coefficientRgDiagonalCount_div_volume_tendsto h₁ h₂ h i

end TiltedIsing.Impl.RG
