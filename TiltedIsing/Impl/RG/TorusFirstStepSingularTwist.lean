-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CorrectFastCovariance
public import TiltedIsing.Impl.RG.GrassmannGaussianAddition
public import TiltedIsing.Impl.Grassmann.Wick

import Mathlib.Tactic

/-!
# Algebraic Gaussian operation at singular twists

The modewise algebraic content of `thm:torus-first-step#singular-twist`,
the proof of Theorem 5.15 [`thm:torus-first-step`]. The cutoff is the first-integration cutoff and
the polynomial operations are the finite Grassmann/Berezin operations.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann

/-- The one-mode slow quadratic coefficient `μ/χ_d`. Its total definition also assigns the
zero coefficient at a zero mode when `χ_d = 1`, without taking an inverse of `μ`
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
noncomputable def singularTwistSlowKernel (μ : ℂ) (χ : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ => μ / (χ : ℂ)

/-- The slow, unnormalized one-mode polynomial `χ_d ∫ exp((μ/χ_d) ψ_b ψ_w) F`.
It is defined at `μ = 0` by the total Grassmann polynomial operations
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
noncomputable def singularTwistSlowPolynomial (χ : ℝ) (μ : ℂ) (F : Algebra 1) : ℂ :=
  (χ : ℂ) * berezin 1
    (F * bilinearExp 1 (singularTwistSlowKernel μ χ))

private theorem singularTwistSlowKernel_det (μ : ℂ) (χ : ℝ) :
    Matrix.det (singularTwistSlowKernel μ χ) = μ / (χ : ℂ) := by
  rw [Matrix.det_fin_one]
  rfl

/-- For a nonzero quadratic coefficient and positive retained cutoff, the normalized slow
expectation multiplied by the original Gaussian normalization is exactly the unnormalized slow
polynomial. This is the cancellation in the display in the proof of Theorem 5.15 [`thm:torus-first-step`]. -/
theorem singularTwist_normalized_slow_identity (χ : ℝ) (hχ : 0 < χ) (μ : ℂ)
    (hμ : μ ≠ 0) (F : Algebra 1) :
    μ * gaussianExpectation (singularTwistSlowKernel μ χ)
        (by
          rw [singularTwistSlowKernel_det]
          exact div_ne_zero hμ (by exact_mod_cast (ne_of_gt hχ))) F =
      singularTwistSlowPolynomial χ μ F := by
  let K := singularTwistSlowKernel μ χ
  have hχC : (χ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hχ)
  have hK : Matrix.det K ≠ 0 := by
    rw [show K = singularTwistSlowKernel μ χ by rfl, singularTwistSlowKernel_det]
    exact div_ne_zero hμ hχC
  have hrewrite := berezin_rewriting K hK F
  change μ * gaussianExpectation K hK F =
    (χ : ℂ) * berezin 1 (F * bilinearExp 1 K)
  rw [hrewrite]
  rw [show Matrix.det K = μ / (χ : ℂ) by
    rw [show K = singularTwistSlowKernel μ χ by rfl, singularTwistSlowKernel_det]]
  field_simp [hχC]

/-- Gaussian addition at one nonsingular intermediate mode, with arbitrary external
Grassmann coefficients left intact. The two covariances are the actual fast and slow pieces
`(1-χ)/μ` and `χ/μ`; the external algebra can contain the rest of the actual insertion
(the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem singularTwist_intermediate_gaussian_addition_external (χ : ℝ) (hχ : 0 < χ)
    (hχlt : χ < 1) (μ : ℂ) (hμ : μ ≠ 0) {d : ℕ}
    (F : GaussianExternalAlgebra 1 d) :
    externalCovarianceFunctional (Matrix.of fun _ _ : Fin 1 => μ⁻¹) F =
      externalCovarianceFunctional
        (firstStepGaussianAdditionDirectSumCovariance
          (Matrix.of fun _ _ : Fin 1 => ((1 - χ : ℝ) : ℂ) / μ)
          (Matrix.of fun _ _ : Fin 1 => (χ : ℂ) / μ))
        (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap 1 d) F) := by
  have hcov :
      Matrix.of (fun _ _ : Fin 1 => ((1 - χ : ℝ) : ℂ) / μ) +
          Matrix.of (fun _ _ : Fin 1 => (χ : ℂ) / μ) =
        Matrix.of (fun _ _ : Fin 1 => μ⁻¹) := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.add_apply, Matrix.of_apply]
    field_simp [hμ]
    push_cast
    ring
  calc
    externalCovarianceFunctional (Matrix.of fun _ _ : Fin 1 => μ⁻¹) F =
        externalCovarianceFunctional
          (Matrix.of (fun _ _ : Fin 1 => ((1 - χ : ℝ) : ℂ) / μ) +
            Matrix.of (fun _ _ : Fin 1 => (χ : ℂ) / μ)) F := by rw [hcov]
    _ = _ := firstStepGaussianAddition_external _ _ F

/-- At a zero mode the slow polynomial still has a total value and reduces to the original
polynomial integral; no normalized expectation or division by the zero coefficient is used. -/
theorem singularTwist_slow_polynomial_at_zero (χ : ℝ) (F : Algebra 1) :
    singularTwistSlowPolynomial χ 0 F = (χ : ℂ) * berezin 1 F := by
  have hform : bilinearForm 1 (singularTwistSlowKernel 0 χ) = 0 := by
    simp [bilinearForm, singularTwistSlowKernel]
  have hexp : bilinearExp 1 (singularTwistSlowKernel 0 χ) = 1 := by
    simp [bilinearExp, finiteExp, hform, Finset.sum_range_succ]
  have hintegral : berezin 1
      (F * bilinearExp 1 (singularTwistSlowKernel 0 χ)) = berezin 1 F := by
    calc
      berezin 1 (F * bilinearExp 1 (singularTwistSlowKernel 0 χ)) =
          berezin 1 (F * 1) := congrArg (fun A : Algebra 1 => berezin 1 (F * A)) hexp
      _ = berezin 1 F := congrArg (berezin 1) (mul_one F)
  unfold singularTwistSlowPolynomial
  rw [hintegral]

/-- A cutoff strictly below one excludes the two zero modes. At either zero the source cutoff
equals one on its prescribed inner ball (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem singularTwist_symbol_ne_zero_of_cutoff_lt_one (D : FirstIntegrationCutoff)
    (k : ℝ × ℝ) (hk : k ∈ momentumSquare) (hχ : D.chi k < 1) :
    kasteleynSymbol D.weights k ≠ 0 := by
  intro hμ
  have hroot := (kasteleynSymbol_zero_iff_liquidRoots D.weights k hk).mp hμ
  have hcut : D.chi k = 1 := by
    rcases hroot with hroot | hroot
    · apply D.chi_one
      exact Or.inl (by rw [hroot]; simp [momentumNorm]; nlinarith [D.d.2])
    · apply D.chi_one
      exact Or.inr (by rw [hroot]; simp [momentumNorm]; nlinarith [D.d.2])
  exact (ne_of_lt hχ) hcut

/-- The singular-twist Gaussian step for every Fourier mode. Fast modes have nonzero quadratic
coefficient and their fast covariance cancels that coefficient. Intermediate modes are
nonsingular, so their normalized slow expectation combines with the original normalization as
the unnormalized slow polynomial. A zero mode has cutoff one and the slow polynomial remains
defined with its zero quadratic coefficient (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_singularTwist (D : FirstIntegrationCutoff) :
    ∀ k : ℝ × ℝ, k ∈ momentumSquare → ∀ F : Algebra 1,
      (D.chi k = 0 →
        kasteleynSymbol D.weights k ≠ 0 ∧
          kasteleynSymbol D.weights k * firstIntegrationFastMultiplier D k = 1) ∧
      (0 < D.chi k → D.chi k < 1 →
        kasteleynSymbol D.weights k ≠ 0 ∧
          ∃ hK : Matrix.det
              (singularTwistSlowKernel (kasteleynSymbol D.weights k) (D.chi k)) ≠ 0,
            kasteleynSymbol D.weights k *
              gaussianExpectation
                (singularTwistSlowKernel (kasteleynSymbol D.weights k) (D.chi k)) hK F =
              singularTwistSlowPolynomial (D.chi k) (kasteleynSymbol D.weights k) F) ∧
      (D.chi k = 1 →
        singularTwistSlowKernel (kasteleynSymbol D.weights k) (D.chi k) 0 0 =
            kasteleynSymbol D.weights k ∧
          (kasteleynSymbol D.weights k ≠ 0 →
            ∃ hK : Matrix.det
                (singularTwistSlowKernel (kasteleynSymbol D.weights k) (D.chi k)) ≠ 0,
              kasteleynSymbol D.weights k *
                gaussianExpectation
                  (singularTwistSlowKernel (kasteleynSymbol D.weights k) (D.chi k)) hK F =
                singularTwistSlowPolynomial (D.chi k) (kasteleynSymbol D.weights k) F) ∧
          (kasteleynSymbol D.weights k = 0 →
            singularTwistSlowPolynomial (D.chi k) (kasteleynSymbol D.weights k) F =
              (D.chi k : ℂ) * berezin 1 F)) := by
  intro k hk F
  have hfast := correctFastCovariance_symbol D k hk
  refine ⟨?_, ?_, ?_⟩
  · intro hχ
    have hμ := singularTwist_symbol_ne_zero_of_cutoff_lt_one D k hk (by rw [hχ]; norm_num)
    refine ⟨hμ, ?_⟩
    rw [hfast, hχ]
    simp
  · intro hχ hχlt
    have hμ := singularTwist_symbol_ne_zero_of_cutoff_lt_one D k hk hχlt
    have hχpos : 0 < D.chi k := hχ
    refine ⟨hμ, ?_⟩
    have hK : Matrix.det (singularTwistSlowKernel
        (kasteleynSymbol D.weights k) (D.chi k)) ≠ 0 := by
      rw [singularTwistSlowKernel_det]
      exact div_ne_zero hμ (by exact_mod_cast ne_of_gt hχpos)
    have hid := singularTwist_normalized_slow_identity (D.chi k) hχpos
      (kasteleynSymbol D.weights k) hμ F
    have heq : (kasteleynSymbol D.weights k) *
        gaussianExpectation
          (singularTwistSlowKernel (kasteleynSymbol D.weights k) (D.chi k)) hK F =
        singularTwistSlowPolynomial (D.chi k) (kasteleynSymbol D.weights k) F := by
      exact hid
    exact ⟨hK, heq⟩
  · intro hχ
    constructor
    · simp [singularTwistSlowKernel, hχ]
    · constructor
      · intro hμ
        have hχpos : 0 < D.chi k := by rw [hχ]; norm_num
        have hK : Matrix.det
            (singularTwistSlowKernel (kasteleynSymbol D.weights k) (D.chi k)) ≠ 0 := by
          rw [singularTwistSlowKernel_det]
          exact div_ne_zero hμ (by exact_mod_cast (ne_of_gt hχpos))
        exact ⟨hK, singularTwist_normalized_slow_identity (D.chi k) hχpos
          (kasteleynSymbol D.weights k) hμ F⟩
      · intro hμ
        have hpoly := singularTwist_slow_polynomial_at_zero (D.chi k) F
        simpa [hμ] using hpoly

/-!
## `thm:torus-first-step#singular-twist`

Lean statement (verbatim):

```lean
theorem torusFirstStep_singularTwist (D : FirstIntegrationCutoff) :
    ∀ k : ℝ × ℝ, k ∈ momentumSquare → ∀ F : Algebra 1,
      (D.chi k = 0 →
        kasteleynSymbol D.weights k ≠ 0 ∧
          kasteleynSymbol D.weights k * firstIntegrationFastMultiplier D k = 1) ∧
      (0 < D.chi k → D.chi k < 1 →
        kasteleynSymbol D.weights k ≠ 0 ∧
          ∃ hK : Matrix.det
              (singularTwistSlowKernel (kasteleynSymbol D.weights k) (D.chi k)) ≠ 0,
            kasteleynSymbol D.weights k *
              gaussianExpectation
                (singularTwistSlowKernel (kasteleynSymbol D.weights k) (D.chi k)) hK F =
              singularTwistSlowPolynomial (D.chi k) (kasteleynSymbol D.weights k) F) ∧
      (D.chi k = 1 →
        singularTwistSlowKernel (kasteleynSymbol D.weights k) (D.chi k) 0 0 =
            kasteleynSymbol D.weights k ∧
          (kasteleynSymbol D.weights k ≠ 0 →
            ∃ hK : Matrix.det
                (singularTwistSlowKernel (kasteleynSymbol D.weights k) (D.chi k)) ≠ 0,
              kasteleynSymbol D.weights k *
                gaussianExpectation
                  (singularTwistSlowKernel (kasteleynSymbol D.weights k) (D.chi k)) hK F =
                singularTwistSlowPolynomial (D.chi k) (kasteleynSymbol D.weights k) F) ∧
          (kasteleynSymbol D.weights k = 0 →
            singularTwistSlowPolynomial (D.chi k) (kasteleynSymbol D.weights k) F =
              (D.chi k : ℂ) * berezin 1 F))
```

- Source modes with `χ_d=0`: the first implication. The exact fast covariance identity is the
  equality in its second clause; nonvanishing follows from the two-zero characterization.
- Source modes with `0<χ_d<1`: the second implication; the proof derives nonvanishing and then
  applies the one-mode Berezin normalization identity.
- Modes with `χ_d=1`, including `μ=0`: the third implication. The slow quadratic coefficient is
  the original `μ`; when `μ≠0` its normalized expectation combines with the original
  normalization, and when `μ=0` its polynomial has a total, undivided value.
- No normalized slow expectation is defined at `μ=0`; the explicit polynomial clause is the
  source's retained zero-mode integral.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`]; graph node
  `thm:torus-first-step#singular-twist`.

-/

/-! ## Intermediate-mode Gaussian addition with retained coefficients

Lean statement (verbatim):

```lean
theorem singularTwist_intermediate_gaussian_addition_external (χ : ℝ) (hχ : 0 < χ)
    (hχlt : χ < 1) (μ : ℂ) (hμ : μ ≠ 0) {d : ℕ}
    (F : GaussianExternalAlgebra 1 d) :
    externalCovarianceFunctional (Matrix.of fun _ _ : Fin 1 => μ⁻¹) F =
      externalCovarianceFunctional
        (firstStepGaussianAdditionDirectSumCovariance
          (Matrix.of fun _ _ : Fin 1 => ((1 - χ : ℝ) : ℂ) / μ)
          (Matrix.of fun _ _ : Fin 1 => (χ : ℂ) / μ))
        (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap 1 d) F)
```

- Intermediate cutoff: `hχ` and `hχlt` select `0 < χ_d < 1`.
- Nonzero actual symbol: `hμ` is the nonsingularity condition for this mode.
- Actual insertion coefficients: `F` is arbitrary over retained Grassmann coefficients, so
  other modes and the source/pattern insertion remain available during this mode integration.
- Covariance split: the two matrices are the fast and slow covariances `(1-χ)/μ` and `χ/μ`;
  the right-hand field map substitutes their sum for the original mode.
- Conclusion: normalized Gaussian convolution holds coefficientwise with the insertion retained.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG

end
