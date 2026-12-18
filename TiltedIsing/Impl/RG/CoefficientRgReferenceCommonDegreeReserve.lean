-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCurvaturePathInput
import Mathlib.Tactic

/-! # Common degree reserve for bulk and finite reference estimates -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The sampled bulk input estimate can use a degree weight at least
as large as the finite-grid reserve fixed before the chart. The stronger
weight is selected by enlarging the Gram bound in the sampled contraction,
with the same shell pairings and the same spatial line bound. The small
activity ball is then common to all prescribed reference prefixes
(§5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgSampledQuarticInput_normAt_le_of_largeDegreeReserve
    {κ₀ c₁ cΓ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (ρmin : ℝ) (hρmin : 0 ≤ ρmin) :
    ∃ κ ρ r K : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ 1 ≤ ρ ∧ ρmin ≤ ρ ∧ 0 < r ∧ 0 < K ∧
      (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt (2 * cΓ) / ρ) ≤ 1) ∧
      ∀ (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ)
        (g : ℕ → JetKernelOneStepPairingData D.shell.p) (e : ℝ),
        0 ≤ e → e ≤ r → (∀ k ≤ j, ‖l k‖ ≤ e) →
        (∀ k ≤ j, ‖z k‖ ≤ 1 / 96) →
        (∀ k < j, Nonempty (JetKernelTreeShellControl (g k) κ₀
          (infraredScale D.shell k) c₁ cΓ)) →
        let _ : JetSamplingKernel := jetF54SamplingKernel D
        ((jetKernelCanonicalIntegration g).flowInput D.shell (criticalComplexCurvatureHistory l z j)
          (JetKernel.zero D.shell.p) j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal (K * e) := by
  let G := max cΓ (ρmin ^ 2)
  have hΓG : cΓ ≤ G := le_max_left _ _
  have hG : 0 < G := hcΓ.trans_le hΓG
  obtain ⟨κ, ρ, r, K, hκ, hκ₀', hρ, hr, hK, hreserve, hinput⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_shellControl hκ₀ hc₁ hG
  have hρ' := zero_lt_one.trans_le hρ
  have hmin : ρmin ≤ Real.sqrt (2 * G) := by
    rw [Real.le_sqrt hρmin (by positivity)]
    have h := le_max_right cΓ (ρmin ^ 2)
    linarith
  have hρlarge : Real.sqrt (2 * G) ≤ ρ := by
    have h := hreserve 1 (by simp)
    have ha : 0 ≤ (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) := by positivity
    have hb : 0 ≤ Real.sqrt (2 * G) / ρ := by positivity
    exact (div_le_one hρ').mp (by linarith)
  refine ⟨κ, ρ, r, K, hκ, hκ₀', hρ, hmin.trans hρlarge, hr, hK, ?_, ?_⟩
  · intro ζ hζ
    refine le_trans ?_ (hreserve ζ hζ)
    gcongr
  · intro D l z j g e he her hl hz hS
    refine hinput D l z j g e he her hl hz (fun k hk => ?_)
    obtain ⟨S⟩ := hS k hk
    have hsq : Real.sqrt (cΓ * infraredScale D.shell k) ≤ Real.sqrt (G * infraredScale D.shell k) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hΓG S.scale_pos.le)
    refine ⟨{ S with
      gram_pos := hG
      left_bound := fun a => (S.left_bound a).trans
        (mul_le_mul_of_nonneg_right hsq (pow_nonneg S.scale_pos.le _))
      right_bound := fun a => (S.right_bound a).trans
        (mul_le_mul_of_nonneg_right hsq (pow_nonneg S.scale_pos.le _)) }⟩

end TiltedIsing.Impl.RG
