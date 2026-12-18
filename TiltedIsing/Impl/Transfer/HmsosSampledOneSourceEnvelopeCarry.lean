-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! # Carry and differentiation in the absolute source envelope -/

public section

namespace TiltedIsing.Impl.RG

/-- Field normalization and the next scale cost at most the area
rescaling factor in the absolute coefficient envelope. This estimate
also covers degree zero, whose normalization power is zero
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceDiscWeight_normalized_half_le
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (u : ℤ × ℤ) (ζ : ℂ) (hζ : ‖ζ⁻¹‖ ≤ 2)
    (i : HmsosSampledSourceCoefficient) :
    hmsosSampledSourceDiscWeight κ ρ (s / 2) u i * ‖ζ⁻¹‖ ^ (i.1 / 2) ≤
      4 * hmsosSampledSourceDiscWeight κ ρ s u i := by
  let l := jetWordOrder i.2.1
  let n := i.1
  have hs₂ : 0 < s / 2 := half_pos hs
  have htwo : (1 : ℝ) ≤ Real.sqrt 2 := by
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hpow : ‖ζ⁻¹‖ ^ (n / 2) ≤ Real.sqrt 2 ^ n := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hζ _).trans ?_
    conv_lhs => rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← pow_mul]
    exact pow_le_pow_right₀ htwo (by omega)
  have hdeg : ((ρ * Real.sqrt (s / 2)) ^ n / (n.factorial : ℝ)) * ‖ζ⁻¹‖ ^ (n / 2) ≤
      (ρ * Real.sqrt s) ^ n / (n.factorial : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq ?_
    rw [div_mul_eq_mul_div, ← mul_pow, mul_assoc, ← Real.sqrt_mul hs₂.le]
    rw [div_mul_cancel₀ s (by norm_num : (2 : ℝ) ≠ 0)]
  have harea : sourceAnchoredAreaWeight κ (s / 2) u i.2.2 ≤
      4 * sourceAnchoredAreaWeight κ s u i.2.2 := by
    have hscale : ((s / 2) ^ 2)⁻¹ = 4 * (s ^ 2)⁻¹ := by
      field_simp
      <;> ring
    unfold sourceAnchoredAreaWeight
    rw [hscale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (jetPositionWeight_scale_mono _ hκ (by linarith : s / 2 ≤ s)) (by positivity)
  have hjet : (s / 2) ^ l ≤ s ^ l := pow_le_pow_left₀ hs₂.le (by linarith) _
  change (((ρ * Real.sqrt (s / 2)) ^ n / (n.factorial : ℝ)) * (s / 2) ^ l *
      sourceAnchoredAreaWeight κ (s / 2) u i.2.2) * ‖ζ⁻¹‖ ^ (n / 2) ≤
    4 * (((ρ * Real.sqrt s) ^ n / (n.factorial : ℝ)) * s ^ l *
      sourceAnchoredAreaWeight κ s u i.2.2)
  calc
    _ = (((ρ * Real.sqrt (s / 2)) ^ n / (n.factorial : ℝ)) * ‖ζ⁻¹‖ ^ (n / 2)) *
        (s / 2) ^ l * sourceAnchoredAreaWeight κ (s / 2) u i.2.2 := by ring
    _ ≤ _ := (mul_le_mul
        (mul_le_mul hdeg hjet (by positivity) (by positivity))
        harea (by unfold sourceAnchoredAreaWeight jetPositionWeight; positivity)
        (by positivity)).trans_eq (by ring)

/-- A linearly vanishing analytic value envelope controls the derivative
on its half-disc with mass at most twice the coefficient envelope.
The bound is usable simultaneously at every degree and position
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceDerivativeEnvelope_of_valueEnvelope
    (G : ℂ → SourceRGRawKernel) {R : ℝ} (hR : 0 < R)
    (w : HmsosSampledSourceCoefficient → ℝ)
    (hG : ∀ i : HmsosSampledSourceCoefficient, DifferentiableOn ℂ
      (fun t => G t i.1 i.2.1 i.2.2) (Metric.ball (0 : ℂ) R))
    (h : HmsosSampledSourceValueEnvelope G R w) :
    ∃ A : HmsosSampledSourceCoefficient → ℝ,
      (∀ i, 0 ≤ A i) ∧ Summable (fun i => w i * A i) ∧
      ∀ i t, t ∈ Metric.ball (0 : ℂ) (R / 2) →
        ‖deriv (fun z => G z i.1 i.2.1 i.2.2) t‖ ≤ A i := by
  obtain ⟨A, hA, hsum, hV⟩ := h
  refine ⟨fun i => 2 * A i, fun i => mul_nonneg (by norm_num) (hA i),
    (hsum.mul_left 2).congr (fun i => by ring), ?_⟩
  intro i t ht
  have hhalf : 0 < R / 2 := half_pos hR
  have hball : Metric.closedBall t (R / 2) ⊆ Metric.ball (0 : ℂ) R := by
    intro z hz
    rw [Metric.mem_ball] at ht ⊢
    rw [Metric.mem_closedBall] at hz
    exact (dist_triangle z t 0).trans_lt (by linarith)
  let f (t : ℂ) := G t i.1 i.2.1 i.2.2
  have hBound (z : ℂ) (hz : z ∈ Metric.sphere t (R / 2)) : ‖f z‖ ≤ A i * R := by
    have hz' := hball (Metric.sphere_subset_closedBall hz)
    rw [Metric.mem_ball, dist_zero_right] at hz'
    exact (hV i z (hball (Metric.sphere_subset_closedBall hz))).trans
      (mul_le_mul_of_nonneg_left hz'.le (hA i))
  have hc := Complex.norm_cderiv_le (f := f) (z := t) hhalf hBound
  rw [Complex.cderiv_eq_deriv Metric.isOpen_ball (hG i) hhalf hball] at hc
  convert hc using 1
  field_simp [hR.ne'] <;> ring

end TiltedIsing.Impl.RG
