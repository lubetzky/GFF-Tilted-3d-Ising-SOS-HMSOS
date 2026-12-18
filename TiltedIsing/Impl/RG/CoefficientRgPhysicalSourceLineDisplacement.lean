-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContinuousShell
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWeightedDifference
import Mathlib.Tactic

/-! # Weighted first differences of the physical shell lines -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ContDiff FourierTransform

/-- The differentiated shell row, evaluated in Euclidean spatial coordinates. -/
@[expose] noncomputable def sourceShellJetInterpolation
    (g : ℝ × ℝ → ℂ) (a b : ℕ) (z : ℂ) : ℂ :=
  shellMultiPartial (shellInverseFourierInterpolation g) (a, b) (z.re, z.im)

private theorem sourceShellJetInterpolation_differentiable
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (a b : ℕ) :
    Differentiable ℝ (sourceShellJetInterpolation g a b) := by
  let F := fun q => infraredMomentumPower a b q * g q
  have hF : Continuous F := ((infraredMomentumPower_contDiff a b).mul hg).continuous
  have hFc : HasCompactSupport F := hc.mul_left
  have hFT := VectorFourier.differentiable_fourierIntegral momentumPairingCLM
    (hF.integrable_of_hasCompactSupport hFc) (infrared_compact_first_moment hF hFc)
  unfold sourceShellJetInterpolation
  rw [shellInverseFourierInterpolation_multiPartial hg hc a b]
  simp_rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral]
  have hmap : Differentiable ℝ (fun z : ℂ =>
      (-z.re / (2 * Real.pi), -z.im / (2 * Real.pi))) := by fun_prop
  exact (hFT.comp hmap).const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)

private theorem norm_sourceShellJetInterpolation_fderiv_le
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (a b : ℕ) (z : ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h₁ : ‖sourceShellJetInterpolation g (a + 1) b z‖ ≤ M)
    (h₂ : ‖sourceShellJetInterpolation g a (b + 1) z‖ ≤ M) :
    ‖fderiv ℝ (sourceShellJetInterpolation g a b) z‖ ≤ 2 * M := by
  have hf := sourceShellJetInterpolation_differentiable hg hc a b
  let e := Complex.equivRealProdCLM
  let F := shellMultiPartial (shellInverseFourierInterpolation g) (a, b)
  have heq : sourceShellJetInterpolation g a b = F ∘ e := rfl
  have hF : Differentiable ℝ F := by
    have hcomp := hf.comp (f := e.symm) e.symm.differentiable
    simpa [heq, Function.comp_assoc] using hcomp
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [heq, fderiv_comp z (hF (e z)) (e.differentiable z)]
  simp only [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply]
  change ‖fderiv ℝ F (e z) (e v)‖ ≤ 2 * M * ‖v‖
  rw [show fderiv ℝ F (e z) (e v) =
    v.re • sourceShellJetInterpolation g (a + 1) b z +
      v.im • sourceShellJetInterpolation g a (b + 1) z from
      shellInverseFourierInterpolation_jet_fderiv_apply hg hc a b (e z) (e v)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ ‖v‖ * M + ‖v‖ * M :=
      add_le_add
        (mul_le_mul (Complex.abs_re_le_norm v) h₁ (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (Complex.abs_im_le_norm v) h₂ (norm_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The spatially weighted first difference of a shell jet keeps one extra
power of scale after summation, with explicit displacement cost. The
jet orders include all physical black and white leg pairs, whose total
derivative order is at most four (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceShellJet_weightedDifference_of_rescaledJets
    (D : AdaptedInfraredCutoffData) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (j : ℕ) (g : ℝ × ℝ → ℂ), ContDiff ℝ ∞ g →
        Function.support g ⊆ adaptedInfraredMomentumAnnulus D j →
        ShellRescaledGevreyJets g (infraredScale D.shell j) A B →
        ∀ a b : ℕ, a + b ≤ 4 → ∀ u : ℤ × ℤ,
          let s := infraredScale D.shell j
          let h (x : ℤ × ℤ) := sourceShellJetInterpolation g a b (jetShellSite x + jetShellSite u) -
            sourceShellJetInterpolation g a b (jetShellSite x)
          Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
            (s * momentumNorm (x.1, x.2))) * ‖h x‖) ∧
          infraredWeightedL1 s c h ≤ C * s ^ (a + b) * ‖jetShellSite u‖ *
            Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖)) := by
  obtain ⟨P, c, hP, hc, hpoint⟩ := shellMultiplier_uniform_pointwise_jet_decay D A B hA hB 5
  obtain ⟨K, hK, hweighted⟩ := sourceShellRow_weightedDifference_of_fderiv c
    D.shell.dStar.val hc D.shell.dStar.property
  refine ⟨2 * P * K, c, by positivity, hc, ?_⟩
  intro j g hg hsupp hjets a b hab u
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hcompact := hasCompactSupport_of_support_adaptedAnnulus D j hsupp
  have hdecay (z : ℂ) :
      ‖fderiv ℝ (sourceShellJetInterpolation g a b) z‖ ≤
        (2 * P * s ^ (2 + (a + b))) * Real.exp (-c * Real.sqrt (s * ‖z‖)) := by
    let M := P * s ^ (2 + (a + b)) * Real.exp (-c * Real.sqrt (s * ‖z‖))
    have bound (i k : ℕ) (hik : i + k = a + b + 1) :
        ‖sourceShellJetInterpolation g i k z‖ ≤ M := by
      unfold sourceShellJetInterpolation M
      have h := hpoint j g hg hsupp hjets i k (by omega) (z.re, z.im)
      rwa [jetKernelOneStep_momentumNorm, show 1 + (i + k) = 2 + (a + b) by omega] at h
    have h := norm_sourceShellJetInterpolation_fderiv_le hg hcompact a b z
      (M := M) (by dsimp [M]; positivity)
      (bound (a + 1) b (by omega)) (bound a (b + 1) (by omega))
    exact h.trans_eq (by dsimp [M]; ring)
  have h := hweighted s (2 * P * s ^ (2 + (a + b))) hs (infraredScale_le_dStar D.shell j)
    (by positivity) _ (sourceShellJetInterpolation_differentiable hg hcompact a b) hdecay u
  refine ⟨h.1, h.2.trans_eq ?_⟩
  let R := Real.exp (c * Real.sqrt (s * ‖jetShellSite u‖))
  change K * (2 * P * s ^ (2 + (a + b)) * ‖jetShellSite u‖ * R) / s ^ 2 =
    2 * P * K * s ^ (a + b) * ‖jetShellSite u‖ * R
  rw [pow_add s 2 (a + b)]
  field_simp

end TiltedIsing.Impl.RG
