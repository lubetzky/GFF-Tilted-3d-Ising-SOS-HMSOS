-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceShellPhysicalTaylor
import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import Mathlib.Tactic

/-! # Forming Taylor series from absolutely summable source contributions -/

public section

namespace TiltedIsing.Impl.RG

open scoped NNReal ENNReal

/-- A joint absolute majorant at the polydisc radius gives the physical
Taylor series after collecting contributions by source degree. The
index at each degree can include endpoint labels, trees and contraction
histories. The radius estimate uses absolute convergence of the
multilinear maps themselves (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem coefficientRgSource_hasFPowerSeriesOnBall_of_normMajorant
    {F : Finset CoefficientRgEdge} {τ : ℕ → Type*}
    (L : (n : ℕ) → τ n →
      ContinuousMultilinearMap ℂ (fun _ : Fin n => CoefficientRgFiniteSource F) ℂ)
    {R : ℝ} (hR : 0 < R)
    (hL : Summable fun a : (Σ n, τ n) => ‖L a.1 a.2‖ * R ^ a.1) :
    let f (A : CoefficientRgFiniteSource F) :=
      ∑' a : (Σ n, τ n), L a.1 a.2 (fun _ => A)
    let p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource F) ℂ :=
      fun n => ∑' a : τ n, L n a
    HasFPowerSeriesOnBall f p 0 (ENNReal.ofReal R) := by
  intro f p
  have hparts := (summable_sigma_of_nonneg (fun (a : Σ n, τ n) =>
    mul_nonneg (norm_nonneg (L a.1 a.2)) (pow_nonneg hR.le a.1))).mp hL
  have hs (n : ℕ) : Summable fun a : τ n => ‖L n a‖ := by
    have h := (hparts.1 n).mul_right (R ^ n)⁻¹
    simpa only [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), mul_one] using h
  have hp (n : ℕ) : ‖p n‖ * R ^ n ≤ ∑' a : τ n, ‖L n a‖ * R ^ n := by
    change ‖∑' a : τ n, L n a‖ * R ^ n ≤ _
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hs n)) (pow_nonneg hR.le n)
  have hpr : Summable fun n => ‖p n‖ * R ^ n :=
    hparts.2.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg (p n)) (pow_nonneg hR.le n)) hp
  have hr : ENNReal.ofReal R ≤ p.radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
    exact p.le_radius_of_summable hpr
  refine ⟨hr, ENNReal.ofReal_pos.mpr hR, ?_⟩
  intro A hA
  have hAn : ‖A‖ < R := by simpa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] using hA
  have ha (a : Σ n, τ n) : ‖L a.1 a.2 (fun _ => A)‖ ≤ ‖L a.1 a.2‖ * R ^ a.1 := by
    refine (ContinuousMultilinearMap.le_opNorm (L a.1 a.2) _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hAn.le _) (norm_nonneg _)
  have hnorm := hL.of_nonneg_of_le (fun a => norm_nonneg (L a.1 a.2 (fun _ => A))) ha
  have hvalue := hnorm.of_norm
  rw [zero_add]
  exact hvalue.hasSum.sigma (fun n => ContinuousMultilinearMap.hasSum_eval
    (hs n).of_norm.hasSum (fun _ : Fin n => A))

end TiltedIsing.Impl.RG
