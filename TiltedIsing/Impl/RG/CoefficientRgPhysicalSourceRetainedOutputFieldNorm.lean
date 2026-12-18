-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedOutputNorm
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredSpatial
import Mathlib.Tactic

/-! # Physical area and field normalization at the next cutoff -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The raw coefficient restores the area divided out in the signed history
representative. The norm at the next cutoff then has the area ratio of
four and the causal field factor. The incoming spatial exponential is retained. Both factors are kept in the degree
budget (eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedOutput_anchoredHalfScaleMass_of_summable
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (W : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    {κ s ρ : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hρ : 0 ≤ ρ) (ζ : ℂ) :
    let Y := (Fin n → JetLeg) × (Fin n → ℤ × ℤ)
    let input (u : Y) := jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) u.2) *
      s ^ jetWordOrder u.1 * ‖W u.1 u.2‖
    let c : ℝ := ((r + 1).factorial : ℝ)⁻¹ *
      (n.factorial : ℝ) / (∏ i, ((a.words i).length.factorial : ℝ))
    let raw (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :=
      ((s ^ 2 : ℝ) : ℂ) * ((c : ℂ) * jetKernelOneStepAlternating W α x)
    let out (u : Y) := (ρ * Real.sqrt (s / 2)) ^ n * (4 * sourceAnchoredAreaWeight κ s 0 u.2) *
      (s / 2) ^ jetWordOrder u.1 *
      ‖sourceRGRawNormalize ζ (sourceRGRawSector raw) n u.1 u.2‖ / (n.factorial : ℝ)
    Summable input → Summable out ∧
      (∑' u, out u) ≤
        (4 * (ρ * Real.sqrt (s / 2)) ^ n * ‖ζ⁻¹‖ ^ (n / 2)) *
          (((r + 1).factorial : ℝ)⁻¹ / (∏ i, ((a.words i).length.factorial : ℝ))) *
          ∑' u, input u := by
  intro Y input c raw out hInput
  let t := s / 2
  let scalar := 4 * (ρ * Real.sqrt t) ^ n * ‖ζ⁻¹‖ ^ (n / 2)
  let mass (u : Y) := jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) u.2) *
    t ^ jetWordOrder u.1 * ‖(c : ℂ) * jetKernelOneStepAlternating W u.1 u.2‖ /
      (n.factorial : ℝ)
  obtain ⟨hMass, hle⟩ := sourceRGRetainedOutput_halfScaleMass_of_summable a W hκ hs.le hInput
  change Summable mass at hMass
  have hraw (u : Y) : sourceRGRawNormalize ζ (sourceRGRawSector raw) n u.1 u.2 =
      ζ⁻¹ ^ (n / 2) * raw u.1 u.2 := by
    simp [sourceRGRawNormalize, sourceRGRawSector]
  have ht : (4 * (s ^ 2)⁻¹) * s ^ 2 = 4 := by
    field_simp
  have hNorm (u : Y) : ‖sourceRGRawNormalize ζ (sourceRGRawSector raw) n u.1 u.2‖ =
      ‖ζ⁻¹‖ ^ (n / 2) * (s ^ 2 * ‖(c : ℂ) * jetKernelOneStepAlternating W u.1 u.2‖) := by
    rw [hraw, norm_mul, norm_pow]
    dsimp only [raw]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
  have hout (u : Y) : out u = scalar * mass u := by
    unfold out mass scalar
    rw [hNorm, sourceAnchoredAreaWeight]
    change (ρ * Real.sqrt t) ^ n * (4 * ((s ^ 2)⁻¹ * _)) * _ * (_ * (s ^ 2 * _)) / _ = _
    linear_combination
      (ρ * Real.sqrt t) ^ n * jetPositionWeight κ s (Fin.cons (0 : ℤ × ℤ) u.2) *
      t ^ jetWordOrder u.1 * ‖ζ⁻¹‖ ^ (n / 2) * ‖(c : ℂ) * jetKernelOneStepAlternating W u.1 u.2‖ /
      (n.factorial : ℝ) * ht
  have hscalar : 0 ≤ scalar := by unfold scalar; positivity
  refine ⟨(hMass.mul_left scalar).congr (fun u => (hout u).symm), ?_⟩
  calc
    (∑' u, out u) = scalar * ∑' u, mass u := by
      rw [← tsum_mul_left]
      exact tsum_congr hout
    _ ≤ scalar * ((((r + 1).factorial : ℝ)⁻¹ /
        (∏ i, ((a.words i).length.factorial : ℝ))) * ∑' u, input u) :=
      mul_le_mul_of_nonneg_left hle hscalar
    _ = _ := (mul_assoc scalar _ _).symm

end TiltedIsing.Impl.RG
