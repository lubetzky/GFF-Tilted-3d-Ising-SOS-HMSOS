-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorRow
public import TiltedIsing.Impl.RG.JetKernelLowFourierSupport
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Exact pairing with an integrated sampling Taylor row

Sampling is applied
at the real interpolation point and then the interpolation integral
is exchanged with the lattice sum by finite absolute mass. This is a
constituent of the subtraction identity, not the assembled identity.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- A sampled, integrated Taylor row pairs with the actual low field
as the integral of its values at the real interpolation points. No
summability or additional regularity premise is imposed on the field. -/
theorem JetLowFunction.taylorSampling_pairing {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k)
    (hR : R ≤ JetSamplingKernel.plateau D k) (hchart : R ≤ Real.pi)
    (r : ℕ) (z : ℤ × ℤ) :
    (∑' y : ℤ × ℤ, jetTaylorSampling D k r z y * φ.latticeValue y) =
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ (r - 1) : ℝ) •
        φ.value (t • (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := JetSamplingKernel.row_bound
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let S := fun y : ℤ × ℤ => fun t : ℝ =>
    JetSamplingKernel.kernel D k
      (t • rgIntegerDisplacement z - rgIntegerDisplacement y)
  let F := fun y : ℤ × ℤ => fun t : ℝ =>
    ((1 - t) ^ (r - 1) : ℝ) • (S y t * φ.latticeValue y)
  let B := ∫ q, ‖φ.density q‖ ∂φ.spectralMeasure
  have hB : 0 ≤ B := integral_nonneg (fun _ => norm_nonneg _)
  have hφ (y : ℤ × ℤ) : ‖φ.latticeValue y‖ ≤ B := φ.norm_value_le _
  have hF (y : ℤ × ℤ) : Continuous (F y) := by
    apply (by fun_prop : Continuous (fun t : ℝ => (1 - t) ^ (r - 1))).smul
    exact (((JetSamplingKernel.continuous D k).comp (by fun_prop)).mul continuous_const)
  have hrow : ∀ᵐ t ∂μ, ∑' y : ℤ × ℤ, ‖F y t‖ₑ ≤ ENNReal.ofReal B * ENNReal.ofReal C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hpow : |(1 - t) ^ (r - 1)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
      exact pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
    have hh := hb D k hd 0 (by norm_num) hc.le (t • rgIntegerDisplacement z)
    simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] at hh
    apply le_trans _ (mul_le_mul_right hh (ENNReal.ofReal B))
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro y
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hB]
    apply ENNReal.ofReal_le_ofReal
    simp only [F, norm_smul, Real.norm_eq_abs, norm_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφ y) (norm_nonneg _))
      (abs_nonneg _)).trans (by
        have hh := mul_le_mul_of_nonneg_right hpow (mul_nonneg (norm_nonneg (S y t)) hB)
        nlinarith)
  have hmass : (∑' y : ℤ × ℤ, ∫⁻ t, ‖F y t‖ₑ ∂μ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun y => (hF y).aestronglyMeasurable.enorm)]
    apply ne_top_of_le_ne_top (b := ENNReal.ofReal B * ENNReal.ofReal C)
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · apply (lintegral_mono_ae hrow).trans_eq
      simp [μ]
  have hi := integral_tsum (μ := μ) (fun y => (hF y).aestronglyMeasurable) hmass
  have hsum (t : ℝ) : (∑' y : ℤ × ℤ, F y t) =
      ((1 - t) ^ (r - 1) : ℝ) •
        φ.value (t • (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)) := by
    change (∑' y : ℤ × ℤ, ((1 - t) ^ (r - 1) : ℝ) • (S y t * φ.latticeValue y)) = _
    rw [tsum_const_smul'']
    have hh : HasSum (fun y : ℤ × ℤ => S y t * φ.latticeValue y)
        (φ.value (t • (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))) := by
      apply ((finTwoArrowEquiv ℤ).hasSum_iff
        (f := fun y : ℤ × ℤ => S y t * φ.latticeValue y)).mp
      simpa [S, JetLowFunction.latticeValue, rgIntegerDisplacement, finTwoArrowEquiv, Function.comp_def]
        using JetSamplingKernel.exact_on_plateau φ D k hd hR hchart (t • (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ))
    exact congrArg (fun a : ℂ => ((1 - t) ^ (r - 1) : ℝ) • a) hh.tsum_eq
  have hterm (y : ℤ × ℤ) : (∫ t, F y t ∂μ) = jetTaylorSampling D k r z y * φ.latticeValue y := by
    rw [jetTaylorSampling, intervalIntegral.integral_of_le (by norm_num), ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    simp [F, S, smul_eq_mul, mul_assoc]
  calc
    _ = ∑' y : ℤ × ℤ, ∫ t, F y t ∂μ := tsum_congr (fun y => (hterm y).symm)
    _ = ∫ t, ∑' y : ℤ × ℤ, F y t ∂μ := hi.symm
    _ = _ := by
      simp_rw [hsum]
      rw [intervalIntegral.integral_of_le (by norm_num)]

end TiltedIsing.Impl.RG
