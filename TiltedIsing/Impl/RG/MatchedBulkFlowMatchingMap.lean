-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionChartBounds
import Mathlib.Tactic

/-! # The plus-chart matching equation, the proof of Theorem 5.29 [`thm:matched-bulk-flow`] -/

public section
namespace TiltedIsing.Impl.RG

/-- The first-integration correction in dimensionless quadratic units,
evaluated at the dressed plus Fermi point. -/
@[expose] noncomputable def matchedBulkFlowCorrection
    (s₀ : ℝ) (σ : ℂ) (gradient : ℂ × ℂ) : PhysicalChartParameter :=
  ((s₀ : ℂ)⁻¹ * σ, gradient)

/-- Equality of the physical and tuned plus jets is the displayed
matching equation. The compensating polynomial adds the chart
parameter to the first-integration correction. -/
theorem matchedBulkFlow_fixed_iff_quadratic
    (y q : PhysicalChartParameter) (s₀ : ℝ) (σ : ℂ) (gradient : ℂ × ℂ) :
    q - matchedBulkFlowCorrection s₀ σ gradient = y ↔
      y + matchedBulkFlowCorrection s₀ σ gradient = q :=
  sub_eq_iff_eq_add.trans (by rw [eq_comm, add_comm])

/-- The continuous map on the source parameter ball. The statement uses
the Euclidean chart norm. The two bounds are for the tuned data and the
first-integration correction at the same parameters and fixed cutoff. -/
theorem matchedBulkFlow_matchingMap_of_continuousJets
    (s₀ b C d : ℝ)
    (q : PhysicalChartParameter → PhysicalChartParameter)
    (σ : PhysicalChartParameter → ℂ)
    (gradient : PhysicalChartParameter → ℂ × ℂ)
    (hs₀ : 0 < s₀)
    (hq : ContinuousOn q {y | physicalChartParameterNorm y ≤ b * s₀})
    (hσ : ContinuousOn σ {y | physicalChartParameterNorm y ≤ b * s₀})
    (hg : ContinuousOn gradient {y | physicalChartParameterNorm y ≤ b * s₀})
    (hqsize : ∀ y, physicalChartParameterNorm y ≤ b * s₀ → ‖q y‖ ≤ C * d)
    (hinput : ∀ y, physicalChartParameterNorm y ≤ b * s₀ →
      s₀⁻¹ * ‖σ y‖ + ‖gradient y‖ ≤ d) :
    let Φ := fun y => q y - matchedBulkFlowCorrection s₀ (σ y) (gradient y)
    ContinuousOn Φ {y | physicalChartParameterNorm y ≤ b * s₀} ∧
    ∀ y, physicalChartParameterNorm y ≤ b * s₀ →
      physicalChartParameterNorm (Φ y) ≤ (3 * (C + 1)) * d := by
  dsimp only
  refine ⟨hq.sub ((continuousOn_const.mul hσ).prodMk hg), ?_⟩
  intro y hy
  have hcorr : ‖matchedBulkFlowCorrection s₀ (σ y) (gradient y)‖ ≤ d := by
    change max ‖(s₀ : ℂ)⁻¹ * σ y‖ ‖gradient y‖ ≤ d
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀]
    exact (max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hs₀.le) (norm_nonneg _)))).trans
      (hinput y hy)
  let v := q y - matchedBulkFlowCorrection s₀ (σ y) (gradient y)
  have h₁ : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have h₂ : ‖v.2.1‖ ≤ ‖v‖ := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : ‖v.2.2‖ ≤ ‖v‖ := (le_max_right _ _).trans (le_max_right _ _)
  have hs (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ ‖v‖) : a ^ 2 ≤ ‖v‖ ^ 2 :=
    pow_le_pow_left₀ ha hb 2
  have hn : physicalChartParameterNorm v ≤ 3 * ‖v‖ := by
    unfold physicalChartParameterNorm
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [hs _ (norm_nonneg _) h₁, hs _ (norm_nonneg _) h₂,
      hs _ (norm_nonneg _) h₃, sq_nonneg ‖v‖]
  calc
    _ ≤ 3 * ‖v‖ := hn
    _ ≤ 3 * (‖q y‖ + ‖matchedBulkFlowCorrection s₀ (σ y) (gradient y)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
    _ ≤ 3 * (C * d + d) :=
      mul_le_mul_of_nonneg_left (add_le_add (hqsize y hy) hcorr) (by norm_num)
    _ = _ := by ring

/-- The radius in the Brouwer step defines an invariant closed ball
inside the chart whenever the beta threshold gives the stated margin. -/
theorem matchedBulkFlow_mapsTo_of_matchingMap
    (Φ : PhysicalChartParameter → PhysicalChartParameter) (s₀ b C d M : ℝ)
    (hd : 0 ≤ d) (hM : C < M) (hchart : M * d < b * s₀)
    (hsmall : ∀ y, physicalChartParameterNorm y ≤ b * s₀ →
      physicalChartParameterNorm (Φ y) ≤ C * d) :
    Set.MapsTo Φ {y | physicalChartParameterNorm y ≤ M * d}
      {y | physicalChartParameterNorm y ≤ M * d} := by
  intro y hy
  exact (hsmall y (hy.trans hchart.le)).trans (mul_le_mul_of_nonneg_right hM.le hd)

end TiltedIsing.Impl.RG
