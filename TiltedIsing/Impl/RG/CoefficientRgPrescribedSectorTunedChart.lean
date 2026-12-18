-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorCentralInputs
import Mathlib.Tactic

/-! # Put the exact-density tuned outputs on a common pressure chart -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Filter Topology

/-- The positive slopes identify the limiting open density of the
selected finite count laws (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem CoefficientRgSelectedSectorSequence.density_tendsto
    {F : RGAdmissible (ℝ × ℝ)} {θ₁ θ₂ : ℝ}
    (s : CoefficientRgSelectedSectorSequence F θ₁ θ₂) (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) :
    Tendsto s.density atTop (𝓝 (coefficientRgOpenDensityOfSlopes θ₁ θ₂ ⟨h₁, h₂⟩)) :=
  coefficientRgDiagonalOpenDensity_tendsto h₁ h₂ s.windings

/-- Fixed-zero tuning supplies pressure-chart outputs at the actual
finite count densities, eventually along every chosen winding
sequence. The pressure chart contains the common liquid neighborhood
of the free limit weight, and the smallness estimate uses the same
temperature scale as the tuned outputs (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgSelectedSectorTunedChart_of_tuning
    (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ r d₀ : ℝ, 0 < r ∧ 0 < d₀ ∧
    ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
      {θ₁ θ₂ : ℝ} (hξ : (θ₁, θ₂) ∈ F.parameterRange)
      (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) {U : Set (ℝ × ℝ)} {NP : ℕ}
      (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP)
      (MP : CoefficientRgMatchedFlowParameters) {C₀ c₀ C₁ : ℝ},
      let ρ₀ := coefficientRgOpenDensityOfSlopes θ₁ θ₂ ⟨h₁, h₂⟩
      K ∈ 𝓝 ρ₀ →
      Metric.closedBall (coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ₀))
        r ⊆ U →
      C₁ * coefficientRgMovingScale C₀ c₀ β ≤ d₀ →
      (∀ ρ ∈ K, CoefficientRgTunedDensityData F β hβ (θ₁, θ₂) hξ MP ρ C₀ c₀ C₁) →
      ∀ s : CoefficientRgSelectedSectorSequence F θ₁ θ₂,
        ∃ u : ℕ+ → U, ∀ᶠ k in atTop,
          s.density k ∈ K ∧ ∃ P : PhysicalDispersionSetup,
            CoefficientRgTunedOutput F β hβ (θ₁, θ₂) hξ MP (s.density k) C₀ c₀ C₁
              (data.weights (u k).val (u k).property) P := by
  classical
  obtain ⟨r, d₀, hr, hd₀, hneigh⟩ := coefficientRgTunedLogWeights_eventually_in_liquidNeighborhood K hK
  refine ⟨r, d₀, hr, hd₀, ?_⟩
  intro F β hβ θ₁ θ₂ hξ h₁ h₂ U NP data MP C₀ c₀ C₁ ρ₀ hρ₀ hU hsmall htune s
  have hz : coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ₀) ∈ U :=
    hU (Metric.mem_closedBall_self hr.le)
  choose w P hp using htune
  let weight (k : ℕ+) :=
    if hk : s.density k ∈ K then w (s.density k) hk else coefficientRgOrientedFreeWeights ρ₀
  have hdensity : Tendsto s.density atTop (𝓝 ρ₀) := s.density_tendsto h₁ h₂
  have hk : ∀ᶠ k in atTop, s.density k ∈ K := hdensity.eventually hρ₀
  have htuned : ∀ᶠ k in atTop, s.density k ∈ K ∧
      ∃ P : PhysicalDispersionSetup,
        CoefficientRgTunedOutput F β hβ (θ₁, θ₂) hξ MP (s.density k) C₀ c₀ C₁ (weight k) P := by
    filter_upwards [hk] with k h
    exact ⟨h, P (s.density k) h, by simpa only [weight, dite_eq_left h] using hp (s.density k) h⟩
  have hδ : ∀ᶠ k in atTop, coefficientRgLiquidWeightRatioDistance (weight k) (s.density k) ≤ d₀ := by
    filter_upwards [htuned] with k h
    obtain ⟨_, P, hP⟩ := h
    have hzero : (0 : ℝ × ℝ) ∈ momentumSquare := by
      change ((-Real.pi ≤ 0 ∧ 0 ≤ Real.pi) ∧ (-Real.pi ≤ 0 ∧ 0 ≤ Real.pi))
      simp [Real.pi_nonneg]
    exact ((le_add_of_nonneg_right
      (norm_nonneg _)).trans (hP.2.2 0 (by decide) 0 hzero)).trans hsmall
  have hmem := (hneigh ρ₀ (mem_of_mem_nhds hρ₀)).2.2.2 hdensity weight hδ
  let u (k : ℕ+) : U := if hk : coefficientRgLogLiquidCoordinates (weight k) ∈ U then
    ⟨coefficientRgLogLiquidCoordinates (weight k), hk⟩ else ⟨_, hz⟩
  refine ⟨u, ?_⟩
  filter_upwards [htuned, hmem] with k ht hball
  obtain ⟨hk, P, hP⟩ := ht
  have hu : (u k).val = coefficientRgLogLiquidCoordinates (weight k) := by
    simp only [u, dite_eq_left (hU hball)]
  have hw : data.weights (u k).val (u k).property = weight k :=
    coefficientRgLogLiquidCoordinates_injective ((data.weights_coordinates _ _).trans hu)
  exact ⟨hk, P, hw ▸ hP⟩

end TiltedIsing.Impl.RG
