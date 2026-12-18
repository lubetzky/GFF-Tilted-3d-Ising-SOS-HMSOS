-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceCoordinateFourier
import Mathlib.Tactic

/-! # Uniform Fourier decay of the actual rescaled shell symbol -/

public section
open MeasureTheory Filter
open scoped ContDiff Topology FourierTransform
namespace TiltedIsing.Impl.RG

/-- Directional differentiation does not enlarge topological support. -/
theorem infraredDirectionalJet_tsupport_subset (v : ℝ × ℝ) (n : ℕ)
    (f : ℝ × ℝ → ℂ) :
    tsupport (infraredDirectionalJet v n f) ⊆ tsupport f := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih => exact (tsupport_fderiv_apply_subset ℝ v).trans ih

/-- A fixed compact integration region converts a coordinate supremum
bound into a uniform L¹ bound. -/
theorem infraredDirectionalJet_integral_le
    {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (v : ℝ × ℝ) (n : ℕ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hsupp : Function.support f ⊆ K)
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ q, ‖infraredDirectionalJet v n f q‖ ≤ A) :
    ∫ q, ‖infraredDirectionalJet v n f q‖ ≤ A * (volume K).toReal := by
  have htsupp : tsupport f ⊆ K := closure_minimal hsupp hK.isClosed
  have hder : Function.support (infraredDirectionalJet v n f) ⊆ K :=
    (subset_tsupport _).trans ((infraredDirectionalJet_tsupport_subset v n f).trans htsupp)
  have hGint : Integrable (fun q => ‖infraredDirectionalJet v n f q‖) :=
    (infraredDirectionalJet_contDiff v n hf).continuous.norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK hder).norm
  have hHint : Integrable (K.indicator (fun _ : ℝ × ℝ => A)) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have hle : (fun q => ‖infraredDirectionalJet v n f q‖) ≤ᵐ[volume]
      K.indicator (fun _ => A) := by
    filter_upwards with q
    by_cases hq : q ∈ K
    · simpa [Set.indicator_of_mem hq] using hb q
    · have hz : infraredDirectionalJet v n f q = 0 := by
        by_contra hn
        exact hq (hder (Function.mem_support.mpr hn))
      simp [Set.indicator_of_notMem hq, hz]
  have h := integral_mono_ae hGint hHint hle
  simpa [integral_indicator hK.measurableSet, measureReal_def, mul_comm] using h

/-- Fixed-support coordinate Gevrey bounds imply Fourier decay with explicit
constants uniform over every function satisfying those bounds. -/
theorem infrared_fourierIntegral_uniform_decay
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ × ℝ → ℂ,
      ContDiff ℝ ∞ f → Function.support f ⊆ K →
      (∀ n q, ‖infraredDirectionalJet (1, 0) n f q‖ ≤
        A * B ^ n * (Nat.factorial n : ℝ) ^ 2) →
      (∀ n q, ‖infraredDirectionalJet (0, 1) n f q‖ ≤
        A * B ^ n * (Nat.factorial n : ℝ) ^ 2) →
      ∀ w, ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ f w‖ ≤ C * Real.exp (-c * Real.sqrt ‖w‖) := by
  let A' := A * ((volume K).toReal + 1)
  have hA' : 0 < A' := by dsimp [A']; positivity
  refine ⟨4 * A', (Real.log 4 / 4) / Real.sqrt B, by positivity,
    div_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num))
      (Real.sqrt_pos.mpr hB), ?_⟩
  intro f hf hsupp hx hy w
  have hL1 (v : ℝ × ℝ) (hv : ∀ n q, ‖infraredDirectionalJet v n f q‖ ≤
      A * B ^ n * (Nat.factorial n : ℝ) ^ 2) (n : ℕ) :
      ∫ q, ‖infraredDirectionalJet v n f q‖ ≤
        A' * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    have h := infraredDirectionalJet_integral_le hf v n hK hsupp
      (A * B ^ n * (Nat.factorial n : ℝ) ^ 2) (by positivity) (hv n)
    calc
      _ ≤ _ := h
      _ ≤ _ := by dsimp [A']; nlinarith [show 0 ≤ A * B ^ n * (Nat.factorial n : ℝ) ^ 2 by positivity]
  have h := infrared_fourierIntegral_decay_of_coordinate_integrals hf
    (HasCompactSupport.of_support_subset_isCompact hK hsupp) A' B hA' hB
      (hL1 _ hx) (hL1 _ hy) w
  convert h using 1
  rw [Real.sqrt_div (norm_nonneg w)]
  congr 2
  ring

/-- The nonlinear rescaled shell symbol has uniform stretched-exponential
Fourier decay. This is the order-zero nonlinear part of the proof of Lemma 5.18 [`lem:infrared-covariance`]. -/
theorem rescaledShellMultiplier_uniform_fourier_decay (D : InfraredShellData) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor w,
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ (rescaledShellMultiplier D j flavor) w‖ ≤
          C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨A, B, hA, hB, hb⟩ := rescaledShellMultiplier_uniform_coordinate_jets D
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) 2) (isCompact_closedBall _ _) A B hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro j flavor w
  have hsm : ContDiff ℝ ∞ (rescaledShellMultiplier D j flavor) := by
    have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => infraredScale D j • q) :=
      contDiff_id.const_smul _
    have h := ((shellMultiplier_contDiff D j flavor).comp hmap).const_smul
      (infraredScale D j : ℂ)
    convert h using 1
    funext q
    rfl
  apply hdec _ hsm
  · intro q hq
    have h := rescaledShellMultiplier_ne_zero_implies_common_annulus D j flavor q hq
    simpa only [Metric.mem_closedBall, dist_zero_right] using (momentumProductNorm_le q).trans h.2
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using hb j flavor q n 0
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using hb j flavor q 0 n

end TiltedIsing.Impl.RG
