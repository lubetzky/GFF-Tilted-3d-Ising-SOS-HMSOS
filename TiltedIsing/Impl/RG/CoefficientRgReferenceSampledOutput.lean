-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import TiltedIsing.Impl.RG.CoefficientRgCurvaturePathInput
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryStepBudget
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import Mathlib.Tactic

/-! # Uniform absolute norm for the unrescaled reference output -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The unrescaled output has finite weighted coefficient norm
on one activity ball for every terminal shell. The reserved exponents
and the activity threshold precede the chart, prescribed histories
and terminal shell. This supplies the sampled finiteness side of the
signed-symbol comparison and of differentiated reference symmetry
(§5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgComplexReferenceOutput_normAt_le_of_shellControl
    {κ₀ c₁ cΓ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ κ ρ r B : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ 1 ≤ ρ ∧ 0 < r ∧ 0 < B ∧
      ∀ (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) (e : ℝ),
        0 ≤ e → e ≤ r → (∀ k ≤ j, ‖l k‖ ≤ e) → (∀ k ≤ j, ‖z k‖ ≤ 1 / 96) →
        (∀ k ≤ j, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D z true k))
          κ₀ (infraredScale D.shell k) c₁ cΓ)) →
        (criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
          (JetKernel.zero D.shell.p) z true j).normAt κ ρ (infraredScale D.shell (j + 1)) ≤
            ENNReal.ofReal (B * e) := by
  obtain ⟨κ, ρ, r, K, hκ, hκ₀', hρ, hr, hK, hreserve, hinput⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_shellControl hκ₀ hc₁ hcΓ
  let E := 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨κ, ρ, min r (cΓ / (c₁ * K)), E * K, hκ, hκ₀', hρ,
    lt_min hr (div_pos hcΓ (mul_pos hc₁ hK)), mul_pos hE hK, ?_⟩
  intro D l z j e he her hl hz hs
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let g := criticalComplexShells D z true
  let G := sourceRGIntegration D g
  let V := G.flowInput D.shell (criticalComplexCurvatureHistory l z j) (JetKernel.zero D.shell.p) j
  have hV : V.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal (K * e) :=
    hinput D l z j (fun k => sourceRGShellPairing D (g k)) e he (her.trans (min_le_left _ _))
      hl hz (fun k hk => hs k hk.le)
  obtain ⟨S⟩ := hs j le_rfl
  obtain ⟨T⟩ := coefficientRgReferenceTreeControl_of_smallerWeight S hκ.le hκ₀'
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  have hR : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    refine le_trans ?_ (hreserve 1 (by simp))
    gcongr
    linarith
  have hbudget : (c₁ / cΓ) * (K * e) ≤ 1 := by
    calc
      _ ≤ (c₁ / cΓ) * (K * (cΓ / (c₁ * K))) := by
        gcongr
        exact her.trans (min_le_right _ _)
      _ = 1 := by field_simp
  have hstep := sourceRGGaussianStep_normalize_normAt_le_of_shellControl D g j hρ' T
    1 (by simp) hR V (mul_nonneg hK.le he) hbudget hV
  have hnorm : (sourceRGGaussianStep D g j V).normalize 1 = sourceRGGaussianStep D g j V := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  rw [hnorm, ← mul_assoc] at hstep
  exact hstep

end TiltedIsing.Impl.RG
