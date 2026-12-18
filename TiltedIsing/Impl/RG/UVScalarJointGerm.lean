-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVJointReassembly
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic

/-! # The centred physical scalar on the common UV source ball -/

public section

open Filter
open scoped NNReal ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- The finite-cutoff vacuum series and the centred scalar majorant give
the principal logarithm of the actual vacuum ratio on the same ball.
Only the centred scalar orders need converge in cutoff. -/
theorem packet9UV_scalarJointGerm_of_centeredMajorant
    (D : AdaptedInfraredCutoffData) (L : ℝ) {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ)
    {R : ℝ≥0} (hR : 0 < R) (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n) :
    let E := ℂ × (Fin m → ℂ)
    let drop : E →L[ℂ] E := (ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).prod 0
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let Z N (z : E) := scalarPart (gmt20SignedUVWeight P packet7C3UVProfile c
      packet7Gaussian z.1 J L N z.2)
    ∀ pN : ℤ → FormalMultilinearSeries ℂ E ℂ, ∀ p : FormalMultilinearSeries ℂ E ℂ,
      let qN N n := pN N n - (pN N n).compContinuousLinearMap (fun _ => drop)
      Summable (fun n => M n * (R : ℝ)^n) → (∑' n, M n * (R : ℝ)^n) < Real.pi →
      (∀ᶠ N : ℤ in atTop, ∀ n, ‖qN N n‖ ≤ M n) →
      (∀ n, Tendsto (fun N => qN N n) atTop (𝓝 (p n))) →
      (∀ᶠ N : ℤ in atTop, ∀ z : E, z ∈ Metric.eball 0 (R : ℝ≥0∞) →
        Summable (fun n => pN N n (fun _ => z)) ∧
        Z N z = Complex.exp (∑' n, pN N n (fun _ => z))) →
      let raw N (z : E) := Complex.log (Z N z / Z N (drop z))
      (∀ᶠ N : ℤ in atTop, HasFPowerSeriesOnBall (raw N) (qN N) 0 R) ∧
        HasFPowerSeriesOnBall (fun z => limUnder (atTop : Filter ℤ) (fun N => raw N z)) p 0 R := by
  intro E drop c P Z pN p qN hSum hSmall hNorm hLimit hVac raw
  have hRadius {f : FormalMultilinearSeries ℂ E ℂ} (hf : ∀ n, ‖f n‖ ≤ M n) :
      (R : ℝ≥0∞) ≤ f.radius :=
    FormalMultilinearSeries.le_radius_of_summable_norm f (hSum.of_nonneg_of_le
      (fun n => by positivity) (fun n => mul_le_mul_of_nonneg_right (hf n) (by positivity)))
  have hDom {f : FormalMultilinearSeries ℂ E ℂ} (hf : ∀ n, ‖f n‖ ≤ M n)
      {z : E} (hz : z ∈ Metric.eball 0 (R : ℝ≥0∞)) (n : ℕ) :
      ‖f n (fun _ => z)‖ ≤ M n * (R : ℝ)^n := by
    have hz' : ‖z‖ ≤ (R : ℝ) := by exact_mod_cast (mem_eball_zero_iff.mp hz).le
    refine ((f n).le_opNorm _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hf n) (pow_le_pow_left₀ (norm_nonneg _) hz' _) (by positivity) (hM n)
  have hFinite : ∀ᶠ N : ℤ in atTop, HasFPowerSeriesOnBall (raw N) (qN N) 0 R := by
    filter_upwards [hNorm, hVac] with N hn hv
    refine ⟨hRadius hn, by exact_mod_cast hR, ?_⟩
    intro z hz
    simp only [zero_add]
    have hz' : drop z ∈ Metric.eball 0 (R : ℝ≥0∞) := by
      apply mem_eball_zero_iff.mpr
      have hnz : ‖drop z‖₊ ≤ ‖z‖₊ := by
        change ‖(z.1, (0 : Fin m → ℂ))‖₊ ≤ ‖z‖₊
        rw [Prod.nnnorm_def, Prod.nnnorm_def, nnnorm_zero, max_eq_left zero_le]
        exact le_max_left _ _
      exact lt_of_le_of_lt
        (by simpa only [enorm_eq_nnnorm, ENNReal.coe_le_coe] using hnz)
        (mem_eball_zero_iff.mp hz)
    obtain ⟨hSumZ, hZ⟩ := hv z hz
    obtain ⟨hSumZ₀, hZ₀⟩ := hv (drop z) hz'
    have hSmall' : ‖∑' n, qN N n (fun _ => z)‖ < Real.pi := by
      have h := hSum.of_nonneg_of_le (fun _ => norm_nonneg _) (hDom hn hz)
      exact ((norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (hDom hn hz) hSum)).trans_lt hSmall
    have hRatio : raw N z = ∑' n, qN N n (fun _ => z) := by
      change Complex.log (Z N z / Z N (drop z)) = _
      rw [hZ, hZ₀, ← Complex.exp_sub, ← hSumZ.tsum_sub hSumZ₀]
      change Complex.log (Complex.exp (∑' n, qN N n (fun _ => z))) = _
      apply Complex.log_exp
      · linarith [Complex.abs_im_le_norm (∑' n, qN N n (fun _ => z)),
          neg_abs_le (∑' n, qN N n (fun _ => z)).im]
      · exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hSmall'.le
    rw [hRatio]
    exact (FormalMultilinearSeries.summable_norm_apply (qN N)
      (Metric.eball_subset_eball (hRadius hn) hz)).of_norm.hasSum
  refine ⟨hFinite, ?_⟩
  have hp : ∀ n, ‖p n‖ ≤ M n :=
    fun n => le_of_tendsto (hLimit n).norm (hNorm.mono fun _ h => h n)
  refine ⟨hRadius hp, by exact_mod_cast hR, ?_⟩
  intro z hz
  simp only [zero_add]
  have hc (n : ℕ) : Tendsto (fun N => qN N n (fun _ => z)) atTop
      (𝓝 (p n (fun _ => z))) :=
    (continuous_eval_const (fun _ : Fin n => z)).continuousAt.tendsto.comp (hLimit n)
  have hLim := tendsto_tsum_of_dominated_convergence hSum hc
    (hNorm.mono fun _ h n => hDom h hz n)
  have hEq := hFinite.mono fun N hN => by
    simpa only [zero_add] using (hN.hasSum hz).tsum_eq
  rw [(hLim.congr' hEq).limUnder_eq]
  exact (p.summable_norm_apply (Metric.eball_subset_eball (hRadius hp) hz)).of_norm.hasSum

end TiltedIsing.Impl.RG.Weak51
