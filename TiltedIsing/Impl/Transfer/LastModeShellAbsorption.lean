-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalShells
public import TiltedIsing.Impl.RG.GrassmannGaussianAddition
public import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussian
import Mathlib.Tactic

/-! # Exact covariance and determinant at one last-mode rescaling -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

private theorem adaptedCutoff_prev_eq_one_of_succ_ne_zero
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ)
    (h : adaptedInfraredCutoff D (j + 1) q ≠ 0) : adaptedInfraredCutoff D j q = 1 := by
  let u := D.A ((infraredScale D.shell j)⁻¹ • q)
  have hu : D.A ((infraredScale D.shell (j + 1))⁻¹ • q) = (2 : ℝ) • u := by
    rw [infraredScale_succ, inv_div, div_eq_mul_inv, mul_smul, map_smul]
  have hsmall : momentumNorm ((2 : ℝ) • u) < 2 := by
    apply lt_of_not_ge
    intro hlarge
    exact h (by rw [adaptedInfraredCutoff, hu, D.shell.chi_zero _ hlarge])
  have hnorm : momentumNorm ((2 : ℝ) • u) = 2 * momentumNorm u := by
    unfold momentumNorm
    change Real.sqrt ((2 * u.1) ^ 2 + (2 * u.2) ^ 2) = _
    rw [show (2 * u.1) ^ 2 + (2 * u.2) ^ 2 = 4 * (u.1 ^ 2 + u.2 ^ 2) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  exact D.shell.chi_one u (by linarith)

/-- The absorbed slow covariance is the actual causal shell in the
original field units plus the next slow covariance. This uses the
support implication `χ_{j+1} ≠ 0 → χ_j = 1`, and applies even at
the two retained zeros (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_absorbedSlowCovariance_eq_causalShell_add_next_of_normalization
    (D : AdaptedInfraredCutoffData) (j : ℕ) (Z z : ℝ)
    (hZ : Z ≠ 0) (hz : 1 + z ≠ 0) (ω : Fin 2) (q : ℝ × ℝ) :
    let L := linearDispersion D.shell ω q
    let R := localDispersion D.shell ω q - L
    let χ := (adaptedInfraredCutoff D j q : ℂ)
    let χ' := (adaptedInfraredCutoff D (j + 1) q : ℂ)
    let Z' := ((Z * (1 + z) : ℝ) : ℂ)
    χ / ((Z : ℂ) * (1 + (z : ℂ) * χ) * L + R) =
      criticalAbsorbedShell D j Z z false ω q / Z' + χ' / (Z' * L + R) := by
  intro L R χ χ' Z'
  have hZ' : Z' ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hZ hz)
  have hshell : criticalAbsorbedShell D j Z z false ω q / Z' =
      (χ - χ') / ((Z : ℂ) * (1 + (z : ℂ) * χ) * L + R) := by
    rw [criticalAbsorbedShell_formula D j Z z hZ]
    simp only [Bool.false_eq_true, ite_false]
    change Z' * ((adaptedInfraredShellCutoff D j q : ℂ) /
      ((Z : ℂ) * (1 + (z : ℂ) * χ) * L + R)) / Z' = _
    rw [mul_div_cancel_left₀ _ hZ']
    simp only [adaptedInfraredShellCutoff, Complex.ofReal_sub, χ, χ']
  rw [hshell]
  by_cases hχ' : adaptedInfraredCutoff D (j + 1) q = 0
  · have hzero : χ' = 0 := by simp only [χ', hχ', Complex.ofReal_zero]
    rw [hzero, sub_zero, zero_div, add_zero]
  · have hχ : χ = 1 := by
      simp only [χ, adaptedCutoff_prev_eq_one_of_succ_ne_zero D j q hχ', Complex.ofReal_one]
    have hden : (Z : ℂ) * (1 + (z : ℂ) * χ) * L + R = Z' * L + R := by
      rw [hχ, mul_one]
      simp only [Z', Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one]
    rw [hden, ← add_div, sub_add_cancel]

/-- The ratio of the discarded diagonal determinants for one scalar
absorption is the exponential of the sum of the source's quadratic
normalization logarithms. The index type contains only the integrated
modes, so all displayed denominators are justified without dividing
by a selected eigenvalue (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_absorbedDeterminantRatio_eq_exp_sum_log_of_nonzero
    {n : ℕ} (Z z : ℂ) (hZ : Z ≠ 0) (χ L R : Fin n → ℂ)
    (hχ : ∀ i, χ i ≠ 0) (hbefore : ∀ i, Z * L i + R i ≠ 0)
    (hafter : ∀ i, Z * (1 + z * χ i) * L i + R i ≠ 0) :
    let before := Matrix.diagonal fun i => (Z * L i + R i) / χ i
    let after := Matrix.diagonal fun i => (Z * (1 + z * χ i) * L i + R i) / χ i
    after.det / before.det =
      Complex.exp (∑ i, Complex.log (1 + z * χ i * L i / (L i + R i / Z))) := by
  intro before after
  dsimp only [before, after]
  rw [Matrix.det_diagonal, Matrix.det_diagonal, ← Finset.prod_div_distrib, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  have hden : L i + R i / Z ≠ 0 := by
    intro h
    apply hbefore i
    have he := congrArg (Z * ·) h
    rw [mul_add, mul_div_cancel₀ _ hZ, mul_zero] at he
    exact he
  have heq : ((Z * (1 + z * χ i) * L i + R i) / χ i) / ((Z * L i + R i) / χ i) =
      1 + z * χ i * L i / (L i + R i / Z) := by
    field_simp [hden, hbefore i, hχ i, hZ]
    ring
  rw [← heq, Complex.exp_log]
  exact div_ne_zero (div_ne_zero (hafter i) (hχ i)) (div_ne_zero (hbefore i) (hχ i))

/-- An exact scalar-absorption step on the active discarded carrier.
The prefactor is the exponential of the same quadratic logarithms as
in the quadrature estimate. The compensated interaction is contracted
with the normalized causal shell and next slow covariance, in original
field units (§5.4.2 [`sec:critical-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_absorbedMoment_eq_causalShellMoment_of_nonzero
    (D : AdaptedInfraredCutoffData) (j : ℕ) (Z z : ℝ)
    (hZ : Z ≠ 0) (hz : 1 + z ≠ 0) {n : ℕ}
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ) (X : Algebra n) :
    let L i := linearDispersion D.shell (ω i) (q i)
    let R i := localDispersion D.shell (ω i) (q i) - L i
    let χ i := (adaptedInfraredCutoff D j (q i) : ℂ)
    let χ' i := (adaptedInfraredCutoff D (j + 1) (q i) : ℂ)
    let Z' := ((Z * (1 + z) : ℝ) : ℂ)
    let μ i := (Z : ℂ) * L i + R i
    let ν i := (Z : ℂ) * (1 + (z : ℂ) * χ i) * L i + R i
    (∀ i, χ i ≠ 0) → (∀ i, μ i ≠ 0) → (∀ i, ν i ≠ 0) →
    let Cshell := Matrix.diagonal fun i => criticalAbsorbedShell D j Z z false (ω i) (q i) / Z'
    let Cnext := Matrix.diagonal fun i => χ' i / (Z' * L i + R i)
    let compensation := bilinearExp n (movingSlowJetKernel (fun i => -(Z : ℂ) * z * L i))
    movingSlowGaussianDensity (movingSlowQuadraticKernel μ χ) X =
      Complex.exp (∑ i, Complex.log (1 + (z : ℂ) * χ i * L i / (L i + R i / Z))) *
        gaussianCovarianceFunctional (firstStepGaussianAdditionDirectSumCovariance Cshell Cnext)
          (ExteriorAlgebra.map (firstStepGaussianAdditionFieldMap n) (X * compensation)) := by
  intro L R χ χ' Z' μ ν hχ hμ hν Cshell Cnext compensation
  let jet i := -(Z : ℂ) * z * L i
  have hjet (i : Fin n) : μ i - ν i = χ i * jet i := by dsimp [μ, ν, jet]; ring
  let K₁ := movingSlowQuadraticKernel μ χ
  let K₂ := movingSlowQuadraticKernel ν χ
  have hm : K₁.det ≠ 0 := by
    change (movingSlowQuadraticKernel μ χ).det ≠ 0
    rw [movingSlowQuadraticKernel, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hμ i) (hχ i)
  have hn : K₂.det ≠ 0 := by
    change (movingSlowQuadraticKernel ν χ).det ≠ 0
    rw [movingSlowQuadraticKernel, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hν i) (hχ i)
  have hratio : K₂.det / K₁.det =
      Complex.exp (∑ i, Complex.log (1 + (z : ℂ) * χ i * L i / (L i + R i / Z))) :=
    lastMode_absorbedDeterminantRatio_eq_exp_sum_log_of_nonzero (Z : ℂ) z
      (Complex.ofReal_ne_zero.mpr hZ) χ L R hχ hμ hν
  have hcov : K₂⁻¹.transpose = Cshell + Cnext := by
    let d i := ν i / χ i
    have hd : IsUnit d := (Pi.isUnit_iff).mpr fun i => (isUnit_iff_ne_zero).mpr
      (div_ne_zero (hν i) (hχ i))
    have hinv (i : Fin n) : Ring.inverse d i = (d i)⁻¹ := by
      calc
        _ = ((hd.unit⁻¹ : (Fin n → ℂ)ˣ) : Fin n → ℂ) i :=
          congrFun (Ring.inverse_unit hd.unit) i
        _ = (↑((hd.apply i).unit⁻¹) : ℂ) := hd.val_inv_apply i
        _ = _ := by simp
    have hsplit (i : Fin n) : (d i)⁻¹ =
        criticalAbsorbedShell D j Z z false (ω i) (q i) / Z' + χ' i / (Z' * L i + R i) := by
      rw [show d i = ν i / χ i from rfl, inv_div]
      exact lastMode_absorbedSlowCovariance_eq_causalShell_add_next_of_normalization
        D j Z z hZ hz (ω i) (q i)
    change (Matrix.diagonal d)⁻¹.transpose = _
    rw [Matrix.inv_diagonal, Matrix.diagonal_transpose]
    ext i k
    by_cases hik : i = k
    · subst k
      simpa only [Cshell, Cnext, Matrix.add_apply, Matrix.diagonal_apply_eq, hinv] using hsplit i
    · simp [Cshell, Cnext, Matrix.diagonal_apply_ne _ hik]
  change movingSlowGaussianDensity K₁ X = _
  rw [movingSlowGaussian_reorganization μ ν χ jet hχ hjet hm hn X, hratio]
  congr 1
  rw [← firstStepGaussianAddition, ← hcov, gaussianCovarianceFunctional_eq_gaussianExpectation _ hn,
    gaussianExpectationLinearMap_apply]
  rfl

end TiltedIsing.Impl.Transfer
