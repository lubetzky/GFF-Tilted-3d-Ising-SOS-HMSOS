-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import Mathlib.Tactic

/-! # Continuous Fourier-jet bounds for displacements of physical shell lines -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ContDiff FourierTransform

/-- Uniform pointwise spatial decay through any fixed derivative order on the
actual continuous shell interpolation (the proof of Lemma 5.18 [`lem:infrared-covariance`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]).
The extra derivative of a four-jet line uses order five. -/
theorem shellMultiplier_uniform_pointwise_jet_decay (D : AdaptedInfraredCutoffData)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (N : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (j : ℕ) (g : ℝ × ℝ → ℂ), ContDiff ℝ ∞ g →
        Function.support g ⊆ adaptedInfraredMomentumAnnulus D j →
        ShellRescaledGevreyJets g (infraredScale D.shell j) A B →
        ∀ a b : ℕ, a + b ≤ N → ∀ x : ℝ × ℝ,
          ‖shellMultiPartial (shellInverseFourierInterpolation g) (a, b) x‖ ≤
            C * infraredScale D.shell j ^ (1 + (a + b)) *
              Real.exp (-c * Real.sqrt (infraredScale D.shell j * momentumNorm x)) := by
  classical
  let R := adaptedRescaledSupportRadius D
  choose C₀ c₀ hC₀ hc₀ hdec using fun i : Fin (N + 1) × Fin (N + 1) =>
    shellRescaled_momentumPower_uniform_fourier_decay R A B
      (adaptedRescaledSupportRadius_pos D) hA hB i.1.val i.2.val
  let Cmax := 1 + ∑ i : Fin (N + 1) × Fin (N + 1), C₀ i
  let cmin := Finset.univ.inf' Finset.univ_nonempty c₀
  have hCmax : 0 < Cmax := by
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hC₀ i).le)
    dsimp [Cmax]
    linarith
  have hcmin : 0 < cmin := by
    dsimp [cmin]
    rw [Finset.lt_inf'_iff]
    exact fun i _ => hc₀ i
  let P : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let Q : ℝ := Real.sqrt (2 * Real.pi * Real.sqrt 2)
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  refine ⟨P * Cmax, cmin / Q, by positivity, div_pos hcmin hQ, ?_⟩
  intro j g hg hsupp hjets a b hab x
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  let i : Fin (N + 1) × Fin (N + 1) := (⟨a, by omega⟩, ⟨b, by omega⟩)
  have hfourier := hdec i (shellRescaledMultiplier g s)
    (shellRescaledMultiplier_contDiff hg s) (shellRescaledMultiplier_support_ball D j hsupp)
    hjets
  have hCi : C₀ i ≤ Cmax := by
    have h := Finset.single_le_sum (f := C₀) (fun k _ => (hC₀ k).le) (Finset.mem_univ i)
    dsimp [Cmax]
    linarith
  have hci : cmin ≤ c₀ i := Finset.inf'_le c₀ (Finset.mem_univ i)
  rw [shellInverseFourierInterpolation_multiPartial_rescaled hg
    (hasCompactSupport_of_support_adaptedAnnulus D j hsupp) s hs a b x]
  have h := infrared_scaledInverse_bound (hC₀ i) (hc₀ i) hfourier s hs (1 + (a + b)) x
  refine h.trans (mul_le_mul ?_ ?_ (Real.exp_nonneg _) (by positivity))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCi hP.le)
      (pow_nonneg hs.le _)
  · apply Real.exp_le_exp.mpr
    have hdiv := div_le_div_of_nonneg_right hci hQ.le
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.sqrt_nonneg (s * momentumNorm x))
    change -(c₀ i / Q) * Real.sqrt (s * momentumNorm x) ≤
      -(cmin / Q) * Real.sqrt (s * momentumNorm x)
    linarith

/-- The jet displacement differentiates the same inverse Fourier row,
adding one momentum factor in the direction of motion. -/
theorem shellInverseFourierInterpolation_jet_fderiv_apply
    {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (a b : ℕ) (x v : ℝ × ℝ) :
    fderiv ℝ (shellMultiPartial (shellInverseFourierInterpolation g) (a, b)) x v =
      v.1 • shellMultiPartial (shellInverseFourierInterpolation g) (a + 1, b) x +
        v.2 • shellMultiPartial (shellInverseFourierInterpolation g) (a, b + 1) x := by
  rw [shellInverseFourierInterpolation_multiPartial hg hc a b,
    shellInverseFourierInterpolation_directional
      ((infraredMomentumPower_contDiff a b).mul hg).continuous hc.mul_left,
    shellInverseFourierInterpolation_multiPartial hg hc (a + 1) b,
    shellInverseFourierInterpolation_multiPartial hg hc a (b + 1)]
  let F := fun a b q => infraredMomentumPower a b q * g q
  have hF (a b : ℕ) : Continuous (F a b) :=
    ((infraredMomentumPower_contDiff a b).mul hg).continuous
  have hFc (a b : ℕ) : HasCompactSupport (F a b) := hc.mul_left
  let phase := fun q : ℝ × ℝ => Complex.exp (Complex.I * (momentumPairing q x : ℂ))
  have hphase : Continuous phase := by
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (momentumPairingCLM.flip x).continuous))
  have hi (a b : ℕ) : Integrable (fun q => F a b q * phase q) :=
    ((hF a b).mul hphase).integrable_of_hasCompactSupport (hFc a b).mul_right
  let P : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  change P • (∫ q, (Complex.I * (momentumPairing q v : ℂ) * F a b q) * phase q) =
    v.1 • (P • (∫ q, F (a + 1) b q * phase q)) +
      v.2 • (P • (∫ q, F a (b + 1) q * phase q))
  rw [smul_comm v.1, smul_comm v.2, ← smul_add]
  congr 1
  have h₁ := integral_smul (μ := volume) v.1 (fun q => F (a + 1) b q * phase q)
  have h₂ := integral_smul (μ := volume) v.2 (fun q => F a (b + 1) q * phase q)
  have hadd := integral_add ((hi (a + 1) b).smul v.1) ((hi a (b + 1)).smul v.2)
  simp only [Pi.smul_apply] at hadd
  rw [← h₁, ← h₂, ← hadd]
  apply integral_congr_ae
  filter_upwards with q
  simp only [F, phase, infraredMomentumPower, momentumPairing, Complex.real_smul,
    pow_succ, Complex.ofReal_add, Complex.ofReal_mul]
  ring

end TiltedIsing.Impl.RG
