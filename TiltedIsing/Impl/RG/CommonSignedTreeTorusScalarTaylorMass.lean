-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-! # Cauchy bounds on the absolute Taylor mass of a repeated source -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal NNReal

private theorem norm_cauchyPowerSeries_eq_iteratedDeriv {f : ℂ → ℂ} {R : ℝ≥0}
    (h : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 R) 0 R) (m : ℕ) :
    ‖cauchyPowerSeries f 0 R m‖ = ‖iteratedDeriv m f 0‖ / m.factorial := by
  have hseries : cauchyPowerSeries f 0 R m =
      FormalMultilinearSeries.ofScalars ℂ (fun k => iteratedDeriv k f 0 / (k.factorial : ℂ)) m := by
    apply ContinuousMultilinearMap.ext
    intro z
    have he := h.factorial_smul (1 : ℂ) m
    rw [← iteratedDeriv_eq_iteratedFDeriv] at he
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_eq_mul_left_iff]
    left
    symm
    rw [div_eq_iff (by exact_mod_cast m.factorial_ne_zero)]
    change iteratedDeriv m f 0 = (cauchyPowerSeries f 0 R m (fun _ => 1)) * _
    simpa only [nsmul_eq_mul, mul_comm] using he.symm
  rw [hseries, FormalMultilinearSeries.ofScalars_norm, norm_div]
  simp

/-- A uniform bound on the sum of absolute values on a complex circle
bounds the sum of absolute Taylor coefficients at its centre. Testing
finite signed sums recovers the whole absolute mass from one Cauchy
estimate, independently of the size of the finite test. -/
theorem scalarTaylorMass_le_of_circleMass {I : Type*} (f : I → ℂ → ℂ)
    {R : ℝ≥0} (hR : 0 < R) (hf : ∀ i, Differentiable ℂ (f i)) (B : ℝ)
    (hB : ∀ z ∈ sphere (0 : ℂ) R,
      Summable (fun i => ‖f i z‖) ∧ (∑' i, ‖f i z‖) ≤ B) (m : ℕ) :
    let p i := cauchyPowerSeries (f i) 0 R
    Summable (fun i => ‖p i m‖) ∧ (∑' i, ‖p i m‖) ≤ B / (R : ℝ)^m := by
  classical
  intro p
  have hRs : 0 < (R : ℝ) := hR
  let d i := iteratedDeriv m (f i) 0
  let u i := (starRingEnd ℂ) (d i) / (‖d i‖ : ℂ)
  have hu (i : I) : ‖u i‖ ≤ 1 := by
    change ‖(starRingEnd ℂ) (d i) / (‖d i‖ : ℂ)‖ ≤ 1
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact div_self_le_one (a := ‖d i‖)
  have hud (i : I) : u i * d i = (‖d i‖ : ℂ) := by
    by_cases h : d i = 0
    · simp [u, h]
    · have hn : (‖d i‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      change ((starRingEnd ℂ) (d i) / (‖d i‖ : ℂ)) * d i = _
      rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) (d i)), Complex.mul_conj,
        ← Complex.sq_norm, Complex.ofReal_pow, pow_two, mul_div_cancel_right₀ _ hn]
  have hfinite (t : Finset I) : (∑ i ∈ t, ‖d i‖) ≤ m.factorial * B / (R : ℝ)^m := by
    let g (z : ℂ) := ∑ i ∈ t, u i * f i z
    have hg : Differentiable ℂ g := Differentiable.fun_sum fun i _ => (hf i).const_mul (u i)
    have hnorm (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : ‖g z‖ ≤ B := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
        (((hB z hz).1.sum_le_tsum t (fun _ _ => norm_nonneg _)).trans (hB z hz).2))
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu i)
    have hd : iteratedDeriv m g 0 = (↑(∑ i ∈ t, ‖d i‖) : ℂ) := by
      change iteratedDeriv m (fun z => ∑ i ∈ t, u i * f i z) 0 = _
      rw [iteratedDeriv_fun_sum (fun i _ => ((hf i).const_mul (u i)).contDiff.contDiffAt)]
      simp only [iteratedDeriv_const_mul_field, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun i _ => hud i
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hRs
      hg.diffContOnCl hnorm
    rw [hd, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at h
    exact h
  have hmass (t : Finset I) : (∑ i ∈ t, ‖p i m‖) ≤ B / (R : ℝ)^m := by
    simp only [p, norm_cauchyPowerSeries_eq_iteratedDeriv
      ((hf _).differentiableOn.hasFPowerSeriesOnBall hR), ← Finset.sum_div]
    rw [div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ)), mul_comm, ← mul_div_assoc]
    exact hfinite t
  have hsum := summable_of_sum_le (fun i => norm_nonneg (p i m)) hmass
  exact ⟨hsum, hsum.tsum_le_of_sum_le hmass⟩

/-- Shrinking the circle radius yields a joint absolute majorant over
rows and Taylor degrees. The row index can be a sigma type of orders
and image fibres when the input circle bound already sums both. -/
theorem scalarTaylorMass_summable_of_circleMass {I : Type*} (f : I → ℂ → ℂ)
    {r R : ℝ≥0} (hr : 0 < r) (hrR : r < R) (hf : ∀ i, Differentiable ℂ (f i)) (B : ℝ)
    (hB : ∀ z ∈ sphere (0 : ℂ) R,
      Summable (fun i => ‖f i z‖) ∧ (∑' i, ‖f i z‖) ≤ B) :
    let p i := cauchyPowerSeries (f i) 0 R
    Summable (fun km : I × ℕ => ‖p km.1 km.2‖ * (r : ℝ)^km.2) ∧
      ∀ i, HasFPowerSeriesOnBall (f i) (p i) 0 r := by
  intro p
  have hR : 0 < R := hr.trans hrR
  have hRs : 0 < (R : ℝ) := hR
  have hrow m := scalarTaylorMass_le_of_circleMass f hR hf B hB m
  constructor
  · suffices h : Summable (fun km : ℕ × I => ‖p km.2 km.1‖ * (r : ℝ)^km.1) from h.prod_symm
    apply (summable_prod_of_nonneg (fun _ => by positivity)).2
    refine ⟨fun m => ((hrow m).1.mul_right ((r : ℝ)^m)), ?_⟩
    have hg := (summable_geometric_of_lt_one (r := (r : ℝ)/R)
      (div_nonneg r.coe_nonneg R.coe_nonneg)
      ((div_lt_one hRs).2 (show (r : ℝ) < R from hrR))).mul_left B
    apply hg.of_nonneg_of_le (fun m => tsum_nonneg fun _ => by positivity)
    intro m
    change (∑' i : I, ‖p i m‖ * (r : ℝ)^m) ≤ B * ((r : ℝ) / R)^m
    rw [tsum_mul_right]
    calc
      _ ≤ (B / (R : ℝ)^m) * (r : ℝ)^m := mul_le_mul_of_nonneg_right (hrow m).2 (by positivity)
      _ = _ := by rw [div_pow, div_mul_eq_mul_div, mul_div_assoc]
  · intro i
    exact ((hf i).differentiableOn.hasFPowerSeriesOnBall hR).mono (by exact_mod_cast hr)
      (by exact_mod_cast hrR.le)

end TiltedIsing.Impl.RG.Packet3

