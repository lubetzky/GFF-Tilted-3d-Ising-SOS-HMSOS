-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralChartDerivatives
import Mathlib.Tactic

/-! # Compact-shape control of the chart derivative energy -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The physical-cell energy of the four Fourier polynomials used in the
shape chart is bounded by a common multiple of the physical (H^2) norm. -/
theorem referenceLatticeChiralChart_energy_le_H2
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ K, ∀ (B : Matrix (Fin 2) (Fin 2) ℝ)
      (hB : B.det ≠ 0) (A : (ℤ × ℤ) →₀ ℂ),
      let f := referenceLatticeChiralWeightedSource B A (fun _ => 1)
      let fx := referenceLatticeChiralWeightedSource B A
        (fun p => (referenceLatticeChiralChartMultipliers S B p).1)
      let fy := referenceLatticeChiralWeightedSource B A
        (fun p => (referenceLatticeChiralChartMultipliers S B p).2)
      let fxy := referenceLatticeChiralWeightedSource B A
        (fun p => (referenceLatticeChiralChartMultipliers S B p).2 *
          (referenceLatticeChiralChartMultipliers S B p).1)
      (∫ z in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
        ‖f z‖ ^ 2 + ‖fy z‖ ^ 2 + (‖fx z‖ ^ 2 + ‖fxy z‖ ^ 2)) ≤
        C * referenceLatticeSourceH2Sq B A := by
  have hc : Continuous (fun S : Matrix (Fin 2) (Fin 2) ℝ => referenceLatticeEntrySum S.transpose) := by
    unfold referenceLatticeEntrySum
    fun_prop
  obtain ⟨c₀, hc₀⟩ := hK.bddAbove_image hc.continuousOn
  let c := max 1 c₀
  have hc₁ : 1 ≤ c := le_max_left _ _
  have hcn : 0 ≤ c := by linarith
  have hc₂ : 1 ≤ c ^ 2 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hc₁ 2
  refine ⟨c ^ 4, by positivity, ?_⟩
  intro S hS B hB A f fx fy fxy
  let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
  let W := referenceLatticeChiralChartMultipliers S B
  let m := fun p => momentumNorm (referenceLatticePeriodicMomentum B p)
  have hSbound : referenceLatticeEntrySum S.transpose ≤ c :=
    (hc₀ ⟨S, hS, rfl⟩).trans (le_max_right _ _)
  have hm (p) : 0 ≤ m p := momentumNorm_nonneg _
  have hw (p) : ‖(W p).1‖ ≤ c * m p ∧ ‖(W p).2‖ ≤ c * m p := by
    obtain ⟨hx, hy⟩ := referenceLatticeMatrixApply_abs_le S.transpose (referenceLatticePeriodicMomentum B p)
    constructor
    · simp only [W, referenceLatticeChiralChartMultipliers, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, one_mul]
      exact hx.trans (mul_le_mul_of_nonneg_right hSbound (hm p))
    · simp only [W, referenceLatticeChiralChartMultipliers, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, one_mul]
      exact hy.trans (mul_le_mul_of_nonneg_right hSbound (hm p))
  have hsquare (p) (z : ℂ) (hz : ‖z‖ ≤ c * m p) :
      1 + ‖z‖ ^ 2 ≤ c ^ 2 * (1 + m p ^ 2) := by
    calc
      _ ≤ 1 + (c * m p) ^ 2 := add_le_add_right (pow_le_pow_left₀ (norm_nonneg z) hz 2) 1
      _ ≤ _ := by rw [mul_pow, mul_add, mul_one]; exact add_le_add_left hc₂ _
  have hp (p) :
      ‖(1 : ℂ) * A p‖ ^ 2 + ‖(W p).2 * A p‖ ^ 2 +
        (‖(W p).1 * A p‖ ^ 2 + ‖((W p).2 * (W p).1) * A p‖ ^ 2) ≤
      c ^ 4 * ((1 + m p ^ 2) ^ 2 * ‖A p‖ ^ 2) := by
    calc
      _ = ((1 + ‖(W p).1‖ ^ 2) * (1 + ‖(W p).2‖ ^ 2)) * ‖A p‖ ^ 2 := by
        simp only [norm_mul, norm_one, one_mul]
        ring
      _ ≤ (c ^ 2 * (1 + m p ^ 2)) * (c ^ 2 * (1 + m p ^ 2)) * ‖A p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hsquare p _ (hw p).1) (hsquare p _ (hw p).2) (by positivity) (by positivity))
          (sq_nonneg _)
      _ = _ := by ring
  have hI (w : (ℤ × ℤ) → ℂ) :
      IntegrableOn (fun z => ‖referenceLatticeChiralWeightedSource B A w z‖ ^ 2) D :=
    (((referenceLatticeChiralWeightedSource_continuous B A w).norm.pow 2).continuousOn.integrableOn_compact
      (ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).isCompact_closure).mono_set
        subset_closure
  let μ : Measure (ℝ × ℝ) := volume.restrict D
  let F₀ := fun z => ‖f z‖ ^ 2
  let F₁ := fun z => ‖fx z‖ ^ 2
  let F₂ := fun z => ‖fy z‖ ^ 2
  let F₁₂ := fun z => ‖fxy z‖ ^ 2
  have h₀ : Integrable F₀ μ := hI _
  have h₁ : Integrable F₁ μ := hI _
  have h₂ : Integrable F₂ μ := hI _
  have h₁₂ : Integrable F₁₂ μ := hI _
  have hParseval (w : (ℤ × ℤ) → ℂ) :
      (∫ z, ‖referenceLatticeChiralWeightedSource B A w z‖ ^ 2 ∂μ) =
        referenceLatticeVolume B * ∑ p ∈ A.support, ‖w p * A p‖ ^ 2 :=
    referenceLatticeChiralFourierSum_integral_norm_sq B hB A.support (fun p => w p * A p)
  change (∫ z, (F₀ + F₂ + (F₁ + F₁₂)) z ∂μ) ≤ _
  rw [show (F₀ + F₂ + (F₁ + F₁₂)) =
    (fun z => (F₀ + F₂) z + (F₁ + F₁₂) z) from rfl,
    integral_add (h₀.add h₂) (h₁.add h₁₂)]
  change (∫ z, F₀ z + F₂ z ∂μ) + (∫ z, F₁ z + F₁₂ z ∂μ) ≤ _
  rw [integral_add h₀ h₂, integral_add h₁ h₁₂]
  simp only [F₀, F₁, F₂, F₁₂, f, fx, fy, fxy, hParseval]
  simp only [← mul_add, ← Finset.sum_add_distrib]
  rw [referenceLatticeSourceH2Sq, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (referenceLatticeVolume_pos B hB).le
  change _ ≤ c ^ 4 * ∑ p ∈ A.support, (1 + m p ^ 2) ^ 2 * ‖A p‖ ^ 2
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => hp p

end TiltedIsing.Impl.RG
