-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedHistorySolve
import Mathlib.Tactic

/-! # Common history radii for the selected sampled tuning problem -/

public section

namespace TiltedIsing.Impl.RG

/-- The compact forcing constant fixes the cutoff ceiling before the
cutoff is selected. A positive common activity cap and the ordinary shell
reserve then give the certification and coordinate radii. Every smaller
Brouwer history uses the same normalization reserve (the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem coefficientRgSampledTuningCertificationRadius_of_caps
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 < L) :
    ∃ cap > (0 : ℝ), ∀ {s allowed shellCap : ℝ},
      0 ≤ s → s ≤ cap → 0 < allowed → 0 < shellCap →
      ∃ ε ρ : ℝ, 0 < ε ∧ 0 < ρ ∧ ρ ≤ ε ∧ ε ≤ allowed ∧
        (∀ e, 0 ≤ e → e ≤ ε → L * e ≤ 1 ∧ L * e ^ 2 ≤ shellCap) ∧
        ∀ t δ : ℝ, |t| ≤ ε / 2 → 0 ≤ δ → δ ≤ ε ^ 2 →
          |t| + criticalFlowHistoryDecayConstant * ρ ≤ ε ∧
          criticalTailConstant * (C * (δ + ε * (ρ + s) + ε ^ 2)) ≤ ρ / 2 ∧
          criticalTailConstant * (C * (ε + s + δ / ε)) ≤ 1 / 2 := by
  obtain ⟨cap, hCap, hContract⟩ := exists_sampledHistoryContractionScale hC
  refine ⟨cap, hCap, ?_⟩
  intro s allowed shellCap hs hsCap hAllowed hShellCap
  let ε := min (min cap allowed) (min L⁻¹ (Real.sqrt (shellCap / L)))
  have hε : 0 < ε := lt_min (lt_min hCap hAllowed)
    (lt_min (inv_pos.mpr hL) (Real.sqrt_pos.2 (div_pos hShellCap hL)))
  have hεCap : ε ≤ cap := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨ρ, hρ, hρε, hNumerics⟩ := hContract s hs hsCap ε hε hεCap
  refine ⟨ε, ρ, hε, hρ, hρε, (min_le_left _ _).trans (min_le_right _ _), ?_, hNumerics⟩
  intro e he heε
  have heInv : e ≤ L⁻¹ := heε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have heRoot : e ≤ Real.sqrt (shellCap / L) := heε.trans ((min_le_right _ _).trans (min_le_right _ _))
  constructor
  · rw [mul_comm, ← le_div_iff₀ hL, one_div]
    exact heInv
  · rw [mul_comm, ← le_div_iff₀ hL]
    exact (pow_le_pow_left₀ he heRoot 2).trans_eq (Real.sq_sqrt (div_pos hShellCap hL).le)

end TiltedIsing.Impl.RG
