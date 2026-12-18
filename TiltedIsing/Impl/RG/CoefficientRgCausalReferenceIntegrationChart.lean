-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceIntegrationAnalytic
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceChartAnalytic

/-! # The reference integration in the full Banach chart

Lemma 5.22 [`lem:reference-history-derivatives`]. Lift the actual unrescaled integration, with common
degree reserve and shell bounds, to the next-scale full chart.
-/

public section

namespace TiltedIsing.Impl.RG

open Classical Metric
open scoped ENNReal

/-- Vary the reference shell and the actual incoming kernels jointly
along a scalar path. The resulting integration is analytic in the
next-scale full chart on the same open disc. -/
theorem coefficientRgReferenceIntegration_chart_analytic_of_shellControl
    (D : AdaptedInfraredCutoffData) (k : ℕ) (V : ℂ → JetKernel D.shell.p)
    (z : ℂ → ℕ → ℂ) (c : ℂ) {R κ ρ s c₁ cΓ M : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hreserve : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hsmall : (c₁ / cΓ) * M ≤ 1)
    (hz : ∀ u ∈ ball c R, AnalyticAt ℂ (fun t => z t k) u ∧ ‖z u k‖ < 1)
    (hcoeff : ∀ u ∈ ball c R, ∀ n a x, AnalyticAt ℂ (fun t => (V t).value n a x) u)
    (hV : ∀ u ∈ ball c R, (V u).normAt κ ρ s ≤ ENNReal.ofReal M)
    (hS : ∀ u ∈ ball c R, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (z u) true k)) κ s c₁ cΓ)) :
    let Q : JetKernelTreeNormParameters := ⟨κ, ρ, s / 2, hρ, half_pos hs⟩
    let g (u : ℂ) := sourceRGShellPairing D (criticalComplexShells D (z u) true k)
    ∃ F : ℂ → JetKernelTreeFullSpace D.shell.p Q,
      AnalyticOnNhd ℂ F (ball c R) ∧
      ∀ u ∈ ball c R, (F u).val =
        (jetKernelCanonicalIntegration (fun _ => g u)).integration k (V u) := by
  intro Q g
  let U (u : ℂ) := (jetKernelCanonicalIntegration (fun _ => g u)).integration k (V u)
  obtain ⟨ha, hb⟩ := coefficientRgReferenceIntegration_coeff_analytic_of_shellControl D k V z c
    hκ hρ hs hc₁ hcΓ hM hreserve hsmall hz hcoeff hV hS
  let F (u : ℂ) : JetKernelTreeFullSpace D.shell.p Q :=
    if hu : u ∈ ball c R then ⟨U u, (hb u hu).trans_lt ENNReal.ofReal_lt_top⟩ else 0
  have he (u : ℂ) (hu : u ∈ ball c R) : (F u).val = U u := by
    simp only [F, dite_eq_left hu]
  refine ⟨F, ?_, he⟩
  apply coefficientRgReferenceChart_analytic_of_coefficients Q F c
    (M := max (2 * M + (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * M +
      2 * (c₁ / cΓ) * M ^ 2)) 0)
  · intro n a x u hu
    exact (ha (n + 2) a x u hu).congr
      (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu)
        (fun v hv => congrArg (fun K : JetKernel D.shell.p => K.value (n + 2) a x) (he v hv).symm))
  · intro u hu
    change ((F u).val.normAt κ ρ (s / 2)).toReal ≤ _
    rw [he u hu]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb u hu)).trans_eq ENNReal.toReal_ofReal'

end TiltedIsing.Impl.RG
