-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3FixedStopComparison
public import TiltedIsing.Impl.Transfer.LastModeActiveShellAbsorption
import Mathlib.Tactic

/-! # Finite Gaussian reorganization at a C.3 stop

The cutoff and kinetic factors are taken on the actual retained carrier.
The determinant factor is common to all marked insertions.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Transfer GMT20Parameters

private theorem one_add_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h
  have hneg : z = -1 := eq_neg_of_add_eq_zero_right h
  rw [hneg, norm_neg, norm_one] at hz
  exact (lt_irrefl _ hz)

/-- A ratio of norm less than one gives a nonzero dressed denominator
at every mode, including the cutoff transition. -/
theorem packet7C3_ratioGuard (P : GMT20Parameters) (c : ℝ) (j : ℕ)
    (z : ℂ) (hz : ‖z‖ < 1) (q : ℝ × ℝ) :
    1 + z * (P.irCutoff c j q : ℂ) ≠ 0 := by
  apply one_add_ne_zero_of_norm_lt_one
  have h₀ : 0 ≤ P.irCutoff c j q := P.chi.nonneg _
  have h₁ : P.irCutoff c j q ≤ 1 := P.chi.le_one _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h₀]
  exact (mul_le_of_le_one_right (norm_nonneg z) h₁).trans_lt hz

/-- A change of ratio in the absorbed multiplier costs the undressed shell
and the ratio difference. Both denominators stay away from zero on the
half-disc. -/
theorem packet7C3_absorbedShell_sub_norm_le (P : GMT20Parameters) (c : ℝ)
    (j : ℕ) (q : ℝ × ℝ) (z z' : ℂ) (hz : ‖z‖ ≤ 1/2) (hz' : ‖z'‖ ≤ 1/2) :
    ‖P.absorbedShell c j z q - P.absorbedShell c j z' q‖ ≤
      4 * ‖(P.irShell c j q : ℂ)‖ * ‖z - z'‖ := by
  let χ := P.irCutoff c j q
  have hχ₀ : 0 ≤ χ := P.chi.nonneg _
  have hχ₁ : χ ≤ 1 := P.chi.le_one _
  have hnorm (a : ℂ) (ha : ‖a‖ ≤ 1/2) : 1/2 ≤ ‖1 + a * (χ : ℂ)‖ := by
    have hsmall : ‖a * (χ : ℂ)‖ ≤ 1/2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ₀]
      exact (mul_le_of_le_one_right (norm_nonneg a) hχ₁).trans ha
    have h := norm_sub_le (1 + a * (χ : ℂ)) (a * (χ : ℂ))
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  have ha := hnorm z hz
  have hb := hnorm z' hz'
  have hden : 1/4 ≤ ‖1 + z * (χ : ℂ)‖ * ‖1 + z' * (χ : ℂ)‖ := by
    exact (by norm_num : (1/4 : ℝ) = (1/2)*(1/2)) ▸
      mul_le_mul ha hb (by norm_num) (norm_nonneg _)
  have hc : ‖1 - (χ : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hχ₁)]
    linarith
  rw [packet7C3_absorbedShell_sub_of_nonzero P c j q z z'
    (packet7C3_ratioGuard _ _ _ _ (hz.trans_lt (by norm_num)) _)
    (packet7C3_ratioGuard _ _ _ _ (hz'.trans_lt (by norm_num)) _),
    norm_div, norm_mul, norm_mul, norm_mul]
  have hdiv := div_le_div_of_nonneg_left (show 0 ≤
    ‖(P.irShell c j q : ℂ)‖ * ‖1 - (χ : ℂ)‖ * ‖z - z'‖ by positivity)
    (by norm_num : (0 : ℝ) < 1/4) hden
  refine hdiv.trans ?_
  have hn := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg (P.irShell c j q : ℂ)) hc) (norm_nonneg (z - z'))
  linarith

private theorem finite_absorbedSplit {m : ℕ} (χ μ : Fin m → ℂ) (z : ℂ)
    (hμ : ∀ i, μ i ≠ 0) (hz : ∀ i, 1 + z * χ i ≠ 0)
    (C₁ C₂ : Matrix (Fin m) (Fin m) ℂ)
    (hC : Matrix.diagonal (fun i => χ i / ((1 + z*χ i)*μ i)) = C₁ + C₂) (X : Algebra m) :
    let jet i := if χ i = 0 then 0 else -(z * μ i)
    gaussianCovarianceFunctional (Matrix.diagonal fun i => χ i / μ i) X =
      (∏ i, (1 + z * χ i)) *
        gaussianCovarianceFunctional (firstStepGaussianAdditionDirectSumCovariance C₁ C₂)
          (ExteriorAlgebra.map (firstStepGaussianAdditionFieldMap m)
            (X * bilinearExp m (movingSlowJetKernel jet))) := by
  intro jet
  let ν i := (1 + z * χ i) * μ i
  have hν i : ν i ≠ 0 := mul_ne_zero (hz i) (hμ i)
  have hjet i : μ i - ν i = χ i * jet i := by
    by_cases hi : χ i = 0 <;> simp only [ν, jet, hi, ite_true, ite_false] <;> ring
  have hzero i (hi : χ i = 0) : jet i = 0 := ite_eq_left hi
  have hratio i : (if χ i = 0 then 1 else ν i / μ i) = 1 + z * χ i := by
    by_cases hi : χ i = 0
    · simp [hi]
    · rw [ite_eq_right hi, show ν i = (1 + z * χ i) * μ i from rfl, mul_div_cancel_right₀ _ (hμ i)]
  have h := lastMode_activeGaussian_absorption_of_nonzero χ μ ν jet
    (fun i _ => hμ i) (fun i _ => hν i) hjet hzero X
  have hdet : (∏ i, if χ i = 0 then 1 else ν i / μ i) = (∏ i, (1 + z * χ i)) :=
    Finset.prod_congr rfl fun i _ => hratio i
  rw [hdet, hC, firstStepGaussianAddition C₁ C₂] at h
  exact h

private theorem retained_absorption_mode (P : GMT20Parameters) (c L : ℝ) (j : ℕ)
    (q : ℝ × ℝ) (D z : ℂ) (hL : (L : ℂ)^2 ≠ 0) (hD : D ≠ 0) (hz : ‖z‖ < 1) :
    let χ := (P.irCutoff c j q : ℂ)
    χ / ((1 + z * χ) * (D / (L : ℂ)^2)) =
      (((L : ℂ)^2 * P.absorbedShell c j z q / D) +
        ((L : ℂ)^2 * (P.irCutoff c (j+1) q : ℂ) / D)) / (1 + z) := by
  intro χ
  have hz' : 1 + z ≠ 0 := one_add_ne_zero_of_norm_lt_one hz
  have hguard : 1 + z * χ ≠ 0 := packet7C3_ratioGuard P c j z hz q
  rw [← add_div, ← mul_add, packet7C3AbsorbedShell_add_retained P c j z q hz']
  change χ / ((1 + z * χ) * (D / (L : ℂ)^2)) =
    (L : ℂ)^2 * (χ * (1 + z) / (1 + z * χ)) / D / (1 + z)
  field_simp [hguard, hD, hz', hL]

/-- Absorbing the scalar jet in the retained finite Gaussian and splitting
its covariance gives the dressed shell plus the next retained covariance,
in the old field units. Take `q` to be the adapted momenta of the finite
carrier and `D` to be their original chiral dispersion. The compensator
is `-z D/L²` in black-white order, on the current cutoff support. -/
theorem packet7C3Gaussian_eq_absorbedSplit {m : ℕ}
    (P : GMT20Parameters) (c L : ℝ) (hL : 0 < L) (j : ℕ)
    (q : Fin m → ℝ × ℝ) (D : Fin m → ℂ) (hD : ∀ i, D i ≠ 0)
    (z : ℂ) (hz : ‖z‖ < 1) (X : Algebra m) :
    let χ i := (P.irCutoff c j (q i) : ℂ)
    let μ i := D i / (L : ℂ)^2
    let jet i := if χ i = 0 then 0 else -(z * μ i)
    let C₁ := Matrix.diagonal fun i => ((L : ℂ)^2 * P.absorbedShell c j z (q i) / D i) / (1 + z)
    let C₂ := Matrix.diagonal fun i =>
      ((L : ℂ)^2 * (P.irCutoff c (j+1) (q i) : ℂ) / D i) / (1 + z)
    gaussianCovarianceFunctional (Matrix.diagonal fun i => (L : ℂ)^2 * χ i / D i) X =
      (∏ i, (1 + z * χ i)) *
        gaussianCovarianceFunctional (firstStepGaussianAdditionDirectSumCovariance C₁ C₂)
          (ExteriorAlgebra.map (firstStepGaussianAdditionFieldMap m)
            (X * bilinearExp m (movingSlowJetKernel jet))) := by
  intro χ μ jet C₁ C₂
  have hL' : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  have hμ i : μ i ≠ 0 := div_ne_zero (hD i) hL'
  have hguard i : 1 + z * χ i ≠ 0 := packet7C3_ratioGuard P c j z hz _
  have hbefore : (fun i => χ i / μ i) = fun i => (L : ℂ)^2 * χ i / D i := by
    funext i
    change χ i / (_ / (L : ℂ)^2) = (L : ℂ)^2 * χ i / _
    rw [div_div_eq_mul_div, mul_comm (χ i)]
  let ν i := (1 + z*χ i) * μ i
  let s₁ i := ((L : ℂ)^2 * P.absorbedShell c j z (q i) / D i) / (1 + z)
  let s₂ i := ((L : ℂ)^2 * (P.irCutoff c (j+1) (q i) : ℂ) / D i) / (1 + z)
  have hmode i : χ i / ν i = s₁ i + s₂ i := by
    have h := retained_absorption_mode P c L j (q i) (D i) z hL' (hD i) hz
    rw [add_div] at h
    exact h
  have hsplit : Matrix.diagonal (fun i => χ i / ν i) = C₁ + C₂ :=
    (congrArg Matrix.diagonal (funext hmode)).trans (Matrix.diagonal_add s₁ s₂).symm
  have h := finite_absorbedSplit χ μ z hμ hguard C₁ C₂ hsplit X
  rw [hbefore] at h
  exact h

/-- The retained-mode covariance uses the multiplier and dispersion of
the modal Gaussian split, with the field factor in the old units. -/
theorem packet7C3_retainedCovariance_eq_mode (G : AdaptedInfraredCutoffData)
    (L : ℝ) (j : ℕ) (i : Fin (irDim (packet7InitialRadius G) L)) :
    let P := packet7C3Parameters G
    let a := (irEquiv (packet7InitialRadius G) L).symm i
    packet7C3RetainedCovariance G L j i =
      (L : ℂ)^2 * (P.irCutoff (packet7InitialRadius G) j (adaptedMode L a.1.val) : ℂ) /
        P.dispersion a.2 (P.modeMomentum L a.1.val) := rfl

/-- The kinetic term that the native recursion subtracts has coefficient
`z D/L²` in black-white order. The sign comes from exchanging the two
field generators in the native quadratic jet. -/
theorem packet7C3_localKinetic_eq_blackWhite (P : GMT20Parameters) (c L : ℝ) (z : ℂ) :
    localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc)) =
      ((L : ℂ)^2)⁻¹ • ∑ n ∈ irModes c L, ∑ w : ℤˣ,
        (z * P.dispersion w (P.modeMomentum L n)) •
          (phiMode c L false n w * phiMode c L true n w) := by
  classical
  unfold localQuadratic
  congr 1
  refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun w _ => ?_
  have hk : (0 : ℂ) + ((adaptedMode L n).1 : ℂ) * (z * Complex.I * P.sqrtDisc) +
      ((adaptedMode L n).2 : ℂ) * (-z * ((w : ℤ) : ℂ) * P.sqrtDisc) =
      -(z * P.dispersion w (P.modeMomentum L n)) := by
    rw [modeMomentum, dispersion_chart]
    ring
  have hs : phiMode c L true n w * phiMode c L false n w =
      -(phiMode c L false n w * phiMode c L true n w) := by
    simp only [phiMode, dite_eq_left hn, TwoBlock.phi]
    exact TwoBlock.gen_anticomm _ _
  simp only [hk, hs, neg_smul, smul_neg, neg_neg]

/-- A common, nonzero Gaussian determinant factor cancels from the
connected two-source scalar. The four hypotheses concern the signed
scalar moments before taking their logarithmic coefficient. -/
theorem Packet7C3MarkedWeight.scalarPart_mixedLog_eq_of_sharedFactor {m n : ℕ}
    (U : Packet7C3MarkedWeight m) (V : Packet7C3MarkedWeight n)
    (a : ℂ) (ha : a ≠ 0) (hV : TwoBlock.scalarPart V.ordinary ≠ 0)
    (h₀ : TwoBlock.scalarPart U.ordinary = a * TwoBlock.scalarPart V.ordinary)
    (h₁ : TwoBlock.scalarPart U.left = a * TwoBlock.scalarPart V.left)
    (h₂ : TwoBlock.scalarPart U.right = a * TwoBlock.scalarPart V.right)
    (h₁₂ : TwoBlock.scalarPart U.mixed = a * TwoBlock.scalarPart V.mixed) :
    TwoBlock.scalarPart U.mixedLog = TwoBlock.scalarPart V.mixedLog := by
  have hU : TwoBlock.scalarPart U.ordinary ≠ 0 := by
    rw [h₀]
    exact mul_ne_zero ha hV
  rw [U.scalarPart_mixedLog hU, V.scalarPart_mixedLog hV, h₀, h₁, h₂, h₁₂]
  simp only [mul_div_mul_left _ _ ha]

end TiltedIsing.Impl.Reference
