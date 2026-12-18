-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGateRevised
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCanonicalQuartic
import TiltedIsing.Impl.Reference.GMT17PrintedSecondTaylorOutgoing
import TiltedIsing.Impl.Reference.GMT17NativeChartOutgoingDivisor
import Mathlib.Tactic

/-! # Second-shell Taylor readouts in the units of the gate -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Rescale a prescribed-prefix bound to physical units (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedPhysicalQuartic_prefix_le {Δ η : ℝ} (hΔ : 0 ≤ Δ)
    {u : ℕ → ℝ} {j : ℕ} (hu : ∀ k ≤ j, |u k| ≤ η) :
    ∀ k ≤ j, |Δ * u k| ≤ Δ * η := by
  intro k hk
  rw [abs_mul, abs_of_nonneg hΔ]
  exact mul_le_mul_of_nonneg_left (hu k hk) hΔ

/-- The Taylor scalar on the history satisfies the fixed-chart quadratic bound. -/
theorem canonicalTaylorRatio_quadratic_prefixV2 (D : AdaptedInfraredCutoffData) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ (j : ℕ) (u : ℕ → ℝ) (η : ℝ), 0 ≤ η → η ≤ r →
        (∀ k ≤ j, |u k| ≤ η) →
        ∀ k ≤ j + 1,
          |(criticalCausalNormalization
            (criticalCanonicalNormalizationJet D (fun n => Δ * u n))).z k| ≤ K * η ^ 2 := by
  intro Δ
  have hΔ : 0 < Δ := abs_pos.mpr D.A.toLinearEquiv.isUnit_det'.ne_zero
  obtain ⟨r, K, hr, hK, H⟩ := canonicalTaylorRatio_quadratic_prefix D
  refine ⟨r / Δ, K * Δ ^ 2, div_pos hr hΔ, by positivity, ?_⟩
  intro j u η hη hηr hu k hk
  have hsmall : Δ * η ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hΔ).mp hηr
  exact (H j (fun n => Δ * u n) (Δ * η) (mul_nonneg hΔ.le hη) hsmall
    (printedPhysicalQuartic_prefix_le hΔ.le hu) k hk).trans_eq (by ring)

/-- Converting the raw Taylor quartic to canonical units transports the
fixed-chart radius `r` to `r / Δ` and the error constant `K` to `K * Δ`. -/
theorem canonicalTaylorRawQuartic_sub_leV2 (D : AdaptedInfraredCutoffData) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ (j : ℕ) (u : ℕ → ℝ) (η : ℝ), 0 ≤ η → η ≤ r →
        (∀ k ≤ j, |u k| ≤ η) →
        let t : ℕ → ℝ := fun k => Δ * u k
        let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
        ‖canonicalReferenceRawQuartic D t ρ j / (Δ : ℂ) - (u j : ℂ)‖ ≤ K * η ^ 2 := by
  intro Δ
  have hΔ : 0 < Δ := abs_pos.mpr D.A.toLinearEquiv.isUnit_det'.ne_zero
  have hΔc : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  obtain ⟨r, K, hr, hK, H⟩ := canonicalTaylorRawQuartic_sub_le D
  refine ⟨r / Δ, K * Δ, div_pos hr hΔ, mul_nonneg hK hΔ.le, ?_⟩
  intro j u η hη hηr hu t ρ
  have hsmall : Δ * η ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hΔ).mp hηr
  have hb := H j t (Δ * η) (mul_nonneg hΔ.le hη) hsmall
    (printedPhysicalQuartic_prefix_le hΔ.le hu)
  rw [show (u j : ℂ) = (t j : ℂ) / (Δ : ℂ) by
    dsimp only [t]
    rw [Complex.ofReal_mul, mul_comm, mul_div_cancel_right₀ _ hΔc],
    ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
  exact (div_le_div_of_nonneg_right hb hΔ.le).trans_eq (by field_simp)

/-- At shell one the checkerboard raw quartic per site and the Taylor
readout in canonical units differ by a quadratic error. The increment
comparison uses the common outgoing Taylor ratio on the physical history. -/
theorem chartCalibratedSecond_quartic_transportV2 (D : AdaptedInfraredCutoffData) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ (a : ℝ) (h : Hist 1) (u : ℕ → ℝ) (η : ℝ),
        0 ≤ η → η ≤ r → |bareCoordinate a| / 4 ≤ η →
        (∀ k ≤ 1, |u k| ≤ η) → ‖KernelChart.z h‖ ≤ 1 / 2 →
        (∀ ω, ‖(h (Fin.last 1)).1.1 ω‖ ≤ η) →
        (∀ ω k, ‖(h (Fin.last 1)).1.2.1 ω k‖ ≤ η) →
        (h (Fin.last 1)).1.2.2 = 2 * (u 1 : ℂ) →
        let t : ℕ → ℝ := fun k => Δ * u k
        let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
        let L := chartCalibratedSecondCellQuartic D.shell a h
        let Q := canonicalReferenceRawQuartic D t ρ 1 / (Δ : ℂ)
        ‖L / 2 - Q‖ ≤ K * η ^ 2 ∧
        ‖quarticIncrement L (ρ 2 : ℂ) (h (Fin.last 1)).1.2.2 / 2 -
          quarticIncrement Q (ρ 2 : ℂ) (u 1 : ℂ)‖ ≤ 4 * K * η ^ 2 := by
  intro Δ
  obtain ⟨r₁, J, hr₁, hJ, Hchart⟩ := chartCalibratedSecond_rawQuartic_le D.shell
  obtain ⟨r₂, T, hr₂, hT, Hcanon⟩ := canonicalTaylorRawQuartic_sub_leV2 D
  obtain ⟨r₃, A, hr₃, hA, Hratio⟩ := canonicalTaylorRatio_quadratic_prefixV2 D
  let b : ℝ := 1 / (2 * (1 + A))
  have hb : 0 < b := by positivity
  refine ⟨min r₁ (min r₂ (min r₃ (min 1 b))), J + T,
    lt_min hr₁ (lt_min hr₂ (lt_min hr₃ (lt_min one_pos hb))), add_nonneg hJ hT, ?_⟩
  intro a h u η hη hηr ha hu hz hν hv hlast t ρ L Q
  have hr₂' := (hηr.trans (min_le_right r₁ _)).trans (min_le_left r₂ _)
  have hη₃' := (hηr.trans (min_le_right r₁ _)).trans (min_le_right r₂ _)
  have hr₃' := hη₃'.trans (min_le_left r₃ _)
  have hη₁ : η ≤ 1 := (hη₃'.trans (min_le_right r₃ _)).trans (min_le_left _ _)
  have hηb : η ≤ b := (hη₃'.trans (min_le_right r₃ _)).trans (min_le_right _ _)
  have hlastBound : ‖(h (Fin.last 1)).1.2.2‖ ≤ 2 * η := by
    rw [hlast, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (hu 1 le_rfl) (by norm_num)
  have hc := Hchart a h η hη (hηr.trans (min_le_left _ _)) ha hz hν hv hlastBound
  rw [hlast, mul_comm (2 : ℂ), mul_div_cancel_right₀ _ (by norm_num)] at hc
  have ht : ‖Q - (u 1 : ℂ)‖ ≤ T * η ^ 2 := Hcanon 1 u η hη hr₂' hu
  have hraw : ‖L / 2 - Q‖ ≤ (J + T) * η ^ 2 := calc
    _ ≤ ‖L / 2 - (u 1 : ℂ)‖ + ‖Q - (u 1 : ℂ)‖ := by
          rw [norm_sub_rev Q (u 1 : ℂ)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ J * η ^ 2 + T * η ^ 2 := add_le_add hc ht
    _ = (J + T) * η ^ 2 := by ring
  have hρ : ‖(ρ 2 : ℂ)‖ ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ A * η ^ 2 := Hratio 1 u η hη hr₃' hu 2 le_rfl
      _ ≤ A * η := mul_le_mul_of_nonneg_left
        (by rw [pow_two]; exact mul_le_of_le_one_right hη hη₁) hA
      _ ≤ (1 + A) * η := mul_le_mul_of_nonneg_right (by linarith) hη
      _ ≤ 1 / 2 := by
        have h := (le_div_iff₀ (show 0 < 2 * (1 + A) by positivity)).mp hηb
        linarith only [h]
  have he : quarticIncrement L (ρ 2 : ℂ) (h (Fin.last 1)).1.2.2 / 2 =
      quarticIncrement (L / 2) (ρ 2 : ℂ) (u 1 : ℂ) := by
    rw [hlast]
    unfold quarticIncrement
    ring
  refine ⟨hraw, ?_⟩
  rw [he]
  have hnorm := chartQuarticIncrement_sub_le_of_outgoingRatios
    (L / 2) Q (ρ 2 : ℂ) (ρ 2 : ℂ) (u 1 : ℂ) hρ hρ
  rw [sub_self, norm_zero, mul_zero, add_zero] at hnorm
  exact hnorm.trans ((mul_le_mul_of_nonneg_left hraw (by norm_num)).trans_eq (by ring))

end TiltedIsing.Impl.Reference.GMT17Printed
