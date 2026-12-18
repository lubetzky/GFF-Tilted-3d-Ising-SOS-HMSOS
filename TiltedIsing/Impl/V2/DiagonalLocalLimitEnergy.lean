-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.LocalFieldBorel
public import TiltedIsing.Frozen.V2.Defs.LocalFieldCoord
public import TiltedIsing.Frozen.V2.Defs.PinnedMode
public import TiltedIsing.Frozen.V2.Defs.IsWindowCutoff
public import TiltedIsing.Impl.Probability.SeparatedIncrementVariance
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
import TiltedIsing.Impl.V2.LocalFieldCoordinates
import TiltedIsing.Impl.V2.PinnedModeScaling
import all TiltedIsing.Impl.V2.PinnedWindowEnergyWeighted
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # Weighted energy of the realized diagonal fields -/

public section

open MeasureTheory
open scoped ContDiff ENNReal
open TiltedIsing.Impl.RG

namespace TiltedIsing.V2

/-- Each realized window has uniformly bounded expected energy at the weaker order
`s / 2`. This is the energy premise of local field tightness. -/
theorem diagonalLocalLimitEnergy_of_realization (μ : ProbabilityMeasure (ℤ × ℤ → ℤ)) (σ : ℝ)
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hroot : ∀ᵐ f ∂(μ : Measure (ℤ × ℤ → ℤ)), coefficientRgCenteredHeight μ 0 f = 0)
    (hstat : TiltedIsing.Impl.Probability.StationaryLatticeIncrements
      (μ : Measure (ℤ × ℤ → ℤ)) (fun h x ↦ (h x : ℝ)))
    (hvar : CoefficientRgLogHeightVariance μ (σ ^ 2)
      (LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) L)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ u, ψ u = 1) {χ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : IsWindowCutoff χ)
    {s : ℝ} (hs : 0 < s) (X : ℕ+ → (ℤ × ℤ → ℤ) → LocalField s χ)
    (hX : ∀ k h j i, (X k h).coord j i =
      testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (pinnedMode s ψ χ j i) h)
    (hXm : ∀ k, Measurable (X k)) :
    ∀ j : ℕ, ∃ C : ℝ, ∀ P ∈ Set.range (fun k ↦
        (⟨(μ : Measure (ℤ × ℤ → ℤ)).map (X k), inferInstance⟩ :
          ProbabilityMeasure (LocalField s χ))),
      ∫⁻ z, ∑' i, ENNReal.ofReal ((z.coord j i / modeWeight (s / 2) i.1) ^ 2)
        ∂(P : Measure (LocalField s χ)) ≤ ENNReal.ofReal C := by
  intro j
  obtain ⟨C, hC⟩ := pinnedWindowEnergy_weighted μ σ L hroot hstat hvar hψ hψc hψ1 hχ j
    (s / 2) (half_pos hs)
  obtain ⟨hSquare, _⟩ := pinnedWindowEnergy_le μ σ L hroot hstat hvar hψ hψc hψ1 hχ j
  refine ⟨C, ?_⟩
  rintro P ⟨k, rfl⟩
  let F (i : (ℤ × ℤ) × Bool) (h : ℤ × ℤ → ℤ) :=
    (testPairing (μ : Measure (ℤ × ℤ → ℤ)) k (pinnedMode (s / 2) ψ χ j i) h) ^ 2
  have hFi (i : (ℤ × ℤ) × Bool) : Integrable (F i) (μ : Measure (ℤ × ℤ → ℤ)) := by
    convert (hSquare k i).const_mul (modeWeight (s / 2) i.1 ^ 2) using 1
    funext h
    simp only [F, testPairing_pinnedMode_mul (μ : Measure (ℤ × ℤ → ℤ)) k ψ χ j i (s / 2),
      mul_pow]
  have hFn (i : (ℤ × ℤ) × Bool) (h : ℤ × ℤ → ℤ) : 0 ≤ F i h := sq_nonneg _
  have hcoord (i : (ℤ × ℤ) × Bool) : Measurable (fun z : LocalField s χ ↦ z.coord j i) :=
    (measurable_pi_apply (j, i)).comp LocalField.measurableEmbedding_coords.measurable
  have hmeas : Measurable (fun z : LocalField s χ ↦
      ∑' i, ENNReal.ofReal ((z.coord j i / modeWeight (s / 2) i.1) ^ 2)) :=
    Measurable.tsum fun i ↦ ((hcoord i).div_const _ |>.pow_const 2).ennreal_ofReal
  have hscale (h : ℤ × ℤ → ℤ) (i : (ℤ × ℤ) × Bool) :
      ((X k h).coord j i / modeWeight (s / 2) i.1) ^ 2 = F i h := by
    have hmode : (fun u ↦ (modeWeight (s / 2) i.1)⁻¹ * pinnedMode s ψ χ j i u) =
        pinnedMode (s / 2) ψ χ j i := by
      funext u
      rw [← div_eq_inv_mul, pinnedMode_div_modeWeight, sub_half]
    rw [hX, div_eq_inv_mul, ← testPairing_const_mul, hmode]
  change (∫⁻ z, ∑' i, ENNReal.ofReal ((z.coord j i / modeWeight (s / 2) i.1) ^ 2)
    ∂(μ : Measure (ℤ × ℤ → ℤ)).map (X k)) ≤ ENNReal.ofReal C
  rw [lintegral_map hmeas (hXm k)]
  simp_rw [hscale]
  rw [lintegral_tsum fun i ↦ (hFi i).aemeasurable.ennreal_ofReal]
  calc
    (∑' i, ∫⁻ h, ENNReal.ofReal (F i h) ∂(μ : Measure (ℤ × ℤ → ℤ))) =
        ∑' i, ENNReal.ofReal (∫ h, F i h ∂(μ : Measure (ℤ × ℤ → ℤ))) := by
      congr with i
      exact (ofReal_integral_eq_lintegral_ofReal (hFi i) (Filter.Eventually.of_forall (hFn i))).symm
    _ = ENNReal.ofReal (∑' i, ∫ h, F i h ∂(μ : Measure (ℤ × ℤ → ℤ))) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ integral_nonneg (hFn i)) (hC k).1).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (hC k).2

end TiltedIsing.V2

end
