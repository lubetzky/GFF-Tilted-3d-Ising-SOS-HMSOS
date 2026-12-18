-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwist
public import TiltedIsing.Impl.RG.InfraredTorusCharacterMomentum

import Mathlib.Tactic

/-!
# Finite-torus assembly for the singular-twist Gaussian step

The source identity is the proof of Theorem 5.15 [`thm:torus-first-step`].  This module assembles the
normalization over the actual shifted quotient-character spectrum for an arbitrary polynomial
on the retained-mode algebra, and multiplies the fast-mode covariance cancellations.  The
zero-mode polynomial is kept as an unnormalized Berezin integral.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann

/-- The diagonal slow quadratic kernel on a finite family of retained modes.  This carrier is
used only when every cutoff is positive; the quotient is by the cutoff, never by the possibly
zero twisted symbol (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
noncomputable def assembledSlowKernel {n : ℕ} (μ : Fin n → ℂ) (χ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => μ i / (χ i : ℂ)

/-- The unnormalized polynomial on the retained finite-mode algebra.  It is defined even when
some twisted symbol vanishes (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
noncomputable def assembledSlowPolynomial {n : ℕ} (μ : Fin n → ℂ) (χ : Fin n → ℝ)
    (F : Algebra n) : ℂ :=
  berezin n (F * bilinearExp n (assembledSlowKernel μ χ))

/-- Retained modes with nonzero original quadratic coefficient. -/
noncomputable def assembledSlowNonsingularModes {n : ℕ} (μ : Fin n → ℂ) : Finset (Fin n) :=
  Finset.univ.filter fun i => μ i ≠ 0

/-- The product of original normalizations on precisely the retained modes whose symbols are
nonzero. -/
noncomputable def assembledSlowNonsingularNormalization {n : ℕ} (μ : Fin n → ℂ)
    (χ : Fin n → ℝ) (_hχ : ∀ i, 0 < χ i) : ℂ :=
  ∏ i ∈ assembledSlowNonsingularModes μ, μ i / (χ i : ℂ)

/-- The mixed slow expectation: normalize the nonzero-symbol modes and leave zero modes inside
the unnormalized Berezin polynomial. The positivity argument ensures its denominator is the
product of nonzero mode normalizations only. -/
noncomputable def assembledSlowMixedExpectation {n : ℕ} (μ : Fin n → ℂ)
    (χ : Fin n → ℝ) (hχ : ∀ i, 0 < χ i) (F : Algebra n) : ℂ :=
  assembledSlowPolynomial μ χ F / assembledSlowNonsingularNormalization μ χ hχ

/-- Twisted symbol attached to one entry of an explicit finite momentum family. -/
noncomputable def finiteTwistedModeSymbol {n : ℕ} (D : FirstIntegrationCutoff)
    (modes : Fin n → ℝ × ℝ) (i : Fin n) : ℂ :=
  kasteleynSymbol D.weights (modes i)

/-- Cutoff attached to one entry of an explicit finite momentum family. -/
def finiteTwistedModeCutoff {n : ℕ} (D : FirstIntegrationCutoff)
    (modes : Fin n → ℝ × ℝ) (i : Fin n) : ℝ :=
  D.chi (modes i)

/-- The Brillouin momentum of a quotient character shifted by a unitary torus twist. -/
@[expose] noncomputable def singularTwistTorusMomentum
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : AddChar (ℤ × ℤ) ℂ)
    (η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) : ℝ × ℝ :=
  infraredCharacterMomentum (infraredShiftedCharacter Γ τ η)

/-- The cutoff value on one actual shifted quotient-character mode. -/
@[expose] noncomputable def singularTwistTorusCutoff
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    (τ : AddChar (ℤ × ℤ) ℂ) (η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) : ℝ :=
  D.chi (singularTwistTorusMomentum Γ τ η)

/-- The twisted Kasteleyn symbol on one actual shifted quotient-character mode. -/
@[expose] noncomputable def singularTwistTorusSymbol
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    (τ : AddChar (ℤ × ℤ) ℂ) (η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) : ℂ :=
  kasteleynSymbol D.weights (singularTwistTorusMomentum Γ τ η)

/-- A character whose shifted cutoff is positive is a retained slow mode. -/
abbrev SingularTwistRetainedCharacter
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    (τ : AddChar (ℤ × ℤ) ℂ) :=
  {η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ // 0 < singularTwistTorusCutoff D Γ τ η}

noncomputable instance singularTwistRetainedCharacterFintype
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) :
    Fintype (SingularTwistRetainedCharacter D Γ τ) := Fintype.ofFinite _

/-- The explicit enumeration of the finite retained-character family. -/
@[expose] noncomputable def singularTwistRetainedCharacterEquiv
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) :
    SingularTwistRetainedCharacter D Γ τ ≃
      Fin (Fintype.card (SingularTwistRetainedCharacter D Γ τ)) :=
  Fintype.equivFin _

/-- The symbol array on the enumerated retained-mode carrier. -/
@[expose] noncomputable def singularTwistRetainedSymbol
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) :
    Fin (Fintype.card (SingularTwistRetainedCharacter D Γ τ)) → ℂ :=
  fun i => singularTwistTorusSymbol D Γ τ
    ((singularTwistRetainedCharacterEquiv D Γ τ).symm i).val

/-- The cutoff array on the enumerated retained-mode carrier. -/
@[expose] noncomputable def singularTwistRetainedCutoff
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) :
    Fin (Fintype.card (SingularTwistRetainedCharacter D Γ τ)) → ℝ :=
  fun i => singularTwistTorusCutoff D Γ τ
    ((singularTwistRetainedCharacterEquiv D Γ τ).symm i).val

/-- The exact source one-mode law, at the momentum of a shifted quotient character. -/
def SingularTwistModeLaw (D : FirstIntegrationCutoff) (q : ℝ × ℝ)
    (_hq : q ∈ momentumSquare) : Prop :=
  ∀ G : Algebra 1,
    (D.chi q = 0 →
      kasteleynSymbol D.weights q ≠ 0 ∧
        kasteleynSymbol D.weights q * firstIntegrationFastMultiplier D q = 1) ∧
    (0 < D.chi q → D.chi q < 1 →
      kasteleynSymbol D.weights q ≠ 0 ∧
        ∃ hK : Matrix.det (singularTwistSlowKernel
            (kasteleynSymbol D.weights q) (D.chi q)) ≠ 0,
          kasteleynSymbol D.weights q *
            gaussianExpectation
              (singularTwistSlowKernel (kasteleynSymbol D.weights q) (D.chi q)) hK G =
            singularTwistSlowPolynomial (D.chi q) (kasteleynSymbol D.weights q) G) ∧
    (D.chi q = 1 →
      singularTwistSlowKernel (kasteleynSymbol D.weights q) (D.chi q) 0 0 =
          kasteleynSymbol D.weights q ∧
        (kasteleynSymbol D.weights q ≠ 0 →
          ∃ hK : Matrix.det (singularTwistSlowKernel
              (kasteleynSymbol D.weights q) (D.chi q)) ≠ 0,
            kasteleynSymbol D.weights q *
              gaussianExpectation
                (singularTwistSlowKernel (kasteleynSymbol D.weights q) (D.chi q)) hK G =
              singularTwistSlowPolynomial (D.chi q) (kasteleynSymbol D.weights q) G) ∧
        (kasteleynSymbol D.weights q = 0 →
          singularTwistSlowPolynomial (D.chi q) (kasteleynSymbol D.weights q) G =
            (D.chi q : ℂ) * berezin 1 G))

/-- Every shifted quotient-character momentum lies in the Brillouin square. -/
theorem singularTwistTorusMomentum_mem (Γ : AddSubgroup (ℤ × ℤ))
    (τ : AddChar (ℤ × ℤ) ℂ) (η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
    singularTwistTorusMomentum Γ τ η ∈ momentumSquare := by
  have h := infraredCharacterMomentum_mem (infraredShiftedCharacter Γ τ η)
  simp only [momentumSquare, Set.mem_prod, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · exact ⟨(abs_le.mp h.1).1, (abs_le.mp h.1).2⟩
  · exact ⟨(abs_le.mp h.2).1, (abs_le.mp h.2).2⟩

/-- A vanishing Kasteleyn symbol lies in the fully retained cutoff region, so its mode is
included in the slow carrier (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem singularTwistTorusCutoff_eq_one_of_symbol_eq_zero
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    (τ : AddChar (ℤ × ℤ) ℂ) (η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ)
    (hμ : singularTwistTorusSymbol D Γ τ η = 0) :
    singularTwistTorusCutoff D Γ τ η = 1 := by
  let q := singularTwistTorusMomentum Γ τ η
  have hq : q ∈ momentumSquare := singularTwistTorusMomentum_mem Γ τ η
  have hroot := (kasteleynSymbol_zero_iff_liquidRoots D.weights q hq).mp hμ
  change D.chi q = 1
  rcases hroot with hr | hr
  · apply D.chi_one
    left
    rw [hr]
    simp [momentumNorm]
    exact D.d.2
  · apply D.chi_one
    right
    rw [hr]
    simp [momentumNorm]
    exact D.d.2

/-- The finite fast-mode carrier consists exactly of the quotient characters with zero cutoff. -/
noncomputable def singularTwistFastCharacters
    (D : FirstIntegrationCutoff) (Γ : AddSubgroup (ℤ × ℤ))
    [Fintype ((ℤ × ℤ) ⧸ Γ)] (τ : AddChar (ℤ × ℤ) ℂ) :
    Finset (AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :=
  Finset.univ.filter fun η => singularTwistTorusCutoff D Γ τ η = 0

private theorem assembledSlowKernel_det {n : ℕ} (μ : Fin n → ℂ) (χ : Fin n → ℝ) :
    Matrix.det (assembledSlowKernel μ χ) = ∏ i, μ i / (χ i : ℂ) := by
  simp [assembledSlowKernel, Matrix.det_diagonal]

/-- On a finite family of retained modes with nonzero symbols, the product of the original
Gaussian normalizations and the normalized slow expectation is the original unnormalized slow
polynomial, for every polynomial on the full Grassmann algebra.  This is the assembled form of
the cancellation in the proof of Theorem 5.15 [`thm:torus-first-step`]. -/
theorem assembledSlow_normalization_identity {n : ℕ} (μ : Fin n → ℂ) (χ : Fin n → ℝ)
    (hχ : ∀ i, 0 < χ i) (hμ : ∀ i, μ i ≠ 0) (F : Algebra n) :
    (∏ i, μ i) * gaussianExpectation (assembledSlowKernel μ χ)
        (by
          rw [assembledSlowKernel_det]
          apply Finset.prod_ne_zero_iff.mpr
          intro i _hi
          exact div_ne_zero (hμ i) (by exact_mod_cast (ne_of_gt (hχ i)))) F =
      (∏ i, (χ i : ℂ)) * assembledSlowPolynomial μ χ F := by
  let K := assembledSlowKernel μ χ
  have hχC : ∀ i, (χ i : ℂ) ≠ 0 := fun i => by
    exact_mod_cast (ne_of_gt (hχ i))
  have hprod : (∏ i, μ i) =
      (∏ i, (χ i : ℂ)) * ∏ i, μ i / (χ i : ℂ) := by
    calc
      (∏ i, μ i) = ∏ i, ((χ i : ℂ) * (μ i / (χ i : ℂ))) := by
        apply Finset.prod_congr rfl
        intro i hi
        field_simp [hχC i]
      _ = (∏ i, (χ i : ℂ)) * ∏ i, μ i / (χ i : ℂ) := by
        rw [Finset.prod_mul_distrib]
  have hK : Matrix.det K ≠ 0 := by
    rw [show K = assembledSlowKernel μ χ by rfl, assembledSlowKernel_det]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    exact div_ne_zero (hμ i) (hχC i)
  calc
    (∏ i, μ i) * gaussianExpectation K hK F =
        ((∏ i, (χ i : ℂ)) * Matrix.det K) * gaussianExpectation K hK F := by
          rw [show Matrix.det K = ∏ i, μ i / (χ i : ℂ) by
            rw [show K = assembledSlowKernel μ χ by rfl, assembledSlowKernel_det]]
          rw [hprod]
    _ = (∏ i, (χ i : ℂ)) *
        (Matrix.det K * gaussianExpectation K hK F) := by ring
    _ = (∏ i, (χ i : ℂ)) * berezin n (F * bilinearExp n K) := by
          rw [berezin_rewriting K hK F]
    _ = (∏ i, (χ i : ℂ)) * assembledSlowPolynomial μ χ F := by
          rfl

/-- A retained zero mode has zero slow quadratic coefficient, and the full slow polynomial
remains the unnormalized Berezin integral on the finite carrier.  No inverse of the symbol is
used (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem assembledSlow_zeroMode_retained {n : ℕ} (μ : Fin n → ℂ) (χ : Fin n → ℝ)
    (i : Fin n) (hχ : χ i = 1) (hμ : μ i = 0) (F : Algebra n) :
    assembledSlowKernel μ χ i i = 0 ∧
      assembledSlowPolynomial μ χ F =
        berezin n (F * bilinearExp n (assembledSlowKernel μ χ)) := by
  constructor
  · simp [assembledSlowKernel, hχ, hμ]
  · rfl

/-- Full finite-mode normalization, including any number of zero modes. The modes with nonzero
symbol are normalized; modes with zero symbol have cutoff one and stay in the unnormalized slow
polynomial (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem assembledSlow_mixed_normalization_identity {n : ℕ} (μ : Fin n → ℂ)
    (χ : Fin n → ℝ) (hχ : ∀ i, 0 < χ i)
    (hzero : ∀ i, μ i = 0 → χ i = 1) (F : Algebra n) :
    (∏ i ∈ assembledSlowNonsingularModes μ, μ i) *
        assembledSlowMixedExpectation μ χ hχ F =
      (∏ i, (χ i : ℂ)) * assembledSlowPolynomial μ χ F := by
  classical
  let N := assembledSlowNonsingularModes μ
  let d := assembledSlowNonsingularNormalization μ χ hχ
  let p := assembledSlowPolynomial μ χ F
  have hχC : ∀ i, (χ i : ℂ) ≠ 0 := fun i => by
    exact_mod_cast (ne_of_gt (hχ i))
  have hd : d ≠ 0 := by
    dsimp [d, assembledSlowNonsingularNormalization, N]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hμi : μ i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact div_ne_zero hμi (hχC i)
  have hnormalization : (∏ i ∈ N, μ i) =
      (∏ i ∈ N, (χ i : ℂ)) * d := by
    dsimp [d, assembledSlowNonsingularNormalization]
    calc
      (∏ i ∈ N, μ i) =
          ∏ i ∈ N, ((χ i : ℂ) * (μ i / (χ i : ℂ))) := by
            apply Finset.prod_congr rfl
            intro i hi
            field_simp [hχC i]
      _ = (∏ i ∈ N, (χ i : ℂ)) *
          ∏ i ∈ N, μ i / (χ i : ℂ) := by rw [Finset.prod_mul_distrib]
  have hcomplement :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ μ i ≠ 0), (χ i : ℂ)) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hμi : μ i = 0 := by
      exact not_ne_iff.mp (Finset.mem_filter.mp hi).2
    simp [hzero i hμi]
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => μ i ≠ 0)
    (f := fun i => (χ i : ℂ))
  have hχprod : (∏ i ∈ N, (χ i : ℂ)) = ∏ i, (χ i : ℂ) := by
    dsimp [N, assembledSlowNonsingularModes] at hsplit ⊢
    rw [← hsplit, hcomplement, mul_one]
  calc
    (∏ i ∈ N, μ i) * assembledSlowMixedExpectation μ χ hχ F =
        ((∏ i ∈ N, (χ i : ℂ)) * d) * (p / d) := by
          rw [hnormalization]
          rfl
    _ = (∏ i ∈ N, (χ i : ℂ)) * p := by
          field_simp [hd]
    _ = (∏ i, (χ i : ℂ)) * assembledSlowPolynomial μ χ F := by
          rw [hχprod]

/-- Simultaneous Gaussian addition on a finite family of nonsingular intermediate modes,
with an arbitrary external Grassmann algebra carrying the partially integrated remainder of
the insertion.  This is the finite-mode form of iterating
`singularTwist_intermediate_gaussian_addition_external`; the determinant/slow-Berezin
normalizations are handled separately by `assembledSlow_mixed_normalization_identity`.
(the proof of Theorem 5.15 [`thm:torus-first-step`].) -/
theorem assembledSlow_intermediateGaussianAddition_external {n d : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ)
    (hμ : ∀ i, μ i ≠ 0) (hχ : ∀ i, 0 < χ i) (hχlt : ∀ i, χ i < 1)
    (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional (Matrix.diagonal fun i => (μ i)⁻¹) F =
      externalCovarianceFunctional
        (firstStepGaussianAdditionDirectSumCovariance
          (Matrix.diagonal fun i => ((1 - χ i : ℝ) : ℂ) / μ i)
          (Matrix.diagonal fun i => (χ i : ℂ) / μ i))
        (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d) F) := by
  have hcov :
      Matrix.diagonal (fun i => ((1 - χ i : ℝ) : ℂ) / μ i) +
          Matrix.diagonal (fun i => (χ i : ℂ) / μ i) =
        Matrix.diagonal (fun i => (μ i)⁻¹) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
      field_simp [hμ i]
      push_cast
      ring
    · simp [hij]
  rw [← hcov]
  exact firstStepGaussianAddition_external _ _ F

/-- Finite Gaussian addition on every nonsingular member of an actual mode family, including
the endpoint cases `χ = 0` and `χ = 1`. The external algebra can contain the singular zero
symbols, so no covariance or normalization is formed by dividing by them. At `χ = 0` the slow
copy has zero covariance; at `χ = 1` the fast copy has zero covariance. This is the finite
all-mode identity to apply to the Fourier-transformed source insertion after the zero-symbol
modes have been placed in the external carrier (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem assembledSlow_finiteGaussianAddition_external {n d : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ)
    (hμ : ∀ i, μ i ≠ 0) (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional (Matrix.diagonal fun i => (μ i)⁻¹) F =
      externalCovarianceFunctional
        (firstStepGaussianAdditionDirectSumCovariance
          (Matrix.diagonal fun i => ((1 - χ i : ℝ) : ℂ) / μ i)
          (Matrix.diagonal fun i => (χ i : ℂ) / μ i))
        (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d) F) := by
  have hcov :
      Matrix.diagonal (fun i => ((1 - χ i : ℝ) : ℂ) / μ i) +
          Matrix.diagonal (fun i => (χ i : ℂ) / μ i) =
        Matrix.diagonal (fun i => (μ i)⁻¹) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
      field_simp [hμ i]
      push_cast
      ring
    · simp [hij]
  rw [← hcov]
  exact firstStepGaussianAddition_external _ _ F

/-! ## Finite all-mode Gaussian addition with a singular external carrier

Lean statement, verbatim:

```lean
theorem assembledSlow_finiteGaussianAddition_external {n d : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ)
    (hμ : ∀ i, μ i ≠ 0) (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional (Matrix.diagonal fun i => (μ i)⁻¹) F =
      externalCovarianceFunctional
        (firstStepGaussianAdditionDirectSumCovariance
          (Matrix.diagonal fun i => ((1 - χ i : ℝ) : ℂ) / μ i)
          (Matrix.diagonal fun i => (χ i : ℂ) / μ i))
        (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d) F)
```

- Integrated modes: `μ` and `hμ` are the actual nonsingular shifted characters; singular
  zero-symbol modes can remain among the external generators of `F`.
- Cutoff cases: `χ` is unrestricted, so the equality includes the degenerate fast covariance
  at `χ = 1` and the degenerate slow covariance at `χ = 0`.
- Mixed insertion: `F` is arbitrary and may contain the partially integrated remainder and
  arbitrary external Grassmann coefficients.
- Conclusion: the original covariance is exactly the direct sum of fast `(1-χ)/μ` and slow
  `χ/μ` covariances after the finite field-sum substitution; only nonsingular modes are divided
  by `μ`.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`]. This is the algebraic addition step; the
  source-facing actual-`rgBerezin` reindexing remains a separate conjunct.
-/

/-! ## Finite intermediate-mode Gaussian addition

```lean
theorem assembledSlow_intermediateGaussianAddition_external {n d : ℕ}
    (μ : Fin n → ℂ) (χ : Fin n → ℝ)
    (hμ : ∀ i, μ i ≠ 0) (hχ : ∀ i, 0 < χ i) (hχlt : ∀ i, χ i < 1)
    (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional (Matrix.diagonal fun i => (μ i)⁻¹) F =
      externalCovarianceFunctional
        (firstStepGaussianAdditionDirectSumCovariance
          (Matrix.diagonal fun i => ((1 - χ i : ℝ) : ℂ) / μ i)
          (Matrix.diagonal fun i => (χ i : ℂ) / μ i))
        (ExteriorAlgebra.map (firstStepGaussianAdditionExternalFieldMap n d) F)
```

- `F` is arbitrary external-coefficient data, so it can carry the already integrated remainder
  when this lemma is applied mode by mode.
- The two diagonal covariance blocks are the finite-family covariances `(1-χ)/μ` and `χ/μ`.
- Every integrated mode is nonsingular by `hμ`; zero-symbol modes must remain in the external
  algebra and are not included in this finite family.
- This is a finite Gaussian-addition identity, not the reindexing theorem that extracts the
  actual `rgBerezin` insertion into this external carrier.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-- Multiplying the modewise fast-covariance identities over any finite family of fast modes
still gives exactly one.  Each local identity is the `χ_d=0` clause of the proved
`torusFirstStep_singularTwist` theorem (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_fastNormalization_product (D : FirstIntegrationCutoff)
    (modes : Finset (ℝ × ℝ))
    (hmodes : ∀ k ∈ modes, k ∈ momentumSquare)
    (hfast : ∀ k ∈ modes, D.chi k = 0) :
    ∏ k ∈ modes,
      kasteleynSymbol D.weights k * firstIntegrationFastMultiplier D k = 1 := by
  classical
  apply Finset.prod_eq_one
  intro k hk
  have hmode := (torusFirstStep_singularTwist D k (hmodes k hk) (1 : Algebra 1)).1
    (hfast k hk)
  exact hmode.2

/-- Assemble the singular-twist identities over the actual shifted Fourier spectrum of a finite
quotient torus.  Fast modes are the zero-cutoff characters; positive-cutoff characters form the
retained Grassmann coordinates.  The polynomial `F` is arbitrary on the full retained algebra,
so its terms may couple different modes (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_singularTwist_quotientAssembly
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (_hτ : ∀ x, ‖τ x‖ = 1)
    (D : FirstIntegrationCutoff)
    (F : Algebra (Fintype.card (SingularTwistRetainedCharacter D Γ τ))) :
    (∀ η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
      SingularTwistModeLaw D (singularTwistTorusMomentum Γ τ η)
        (singularTwistTorusMomentum_mem Γ τ η)) ∧
    (∏ η ∈ singularTwistFastCharacters D Γ τ,
      singularTwistTorusSymbol D Γ τ η *
        firstIntegrationFastMultiplier D (singularTwistTorusMomentum Γ τ η) = 1) ∧
    (∀ η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
      singularTwistTorusSymbol D Γ τ η = 0 →
        singularTwistTorusCutoff D Γ τ η = 1) ∧
    (∏ i ∈ assembledSlowNonsingularModes (singularTwistRetainedSymbol D Γ τ),
        singularTwistRetainedSymbol D Γ τ i) *
        assembledSlowMixedExpectation (singularTwistRetainedSymbol D Γ τ)
          (singularTwistRetainedCutoff D Γ τ)
          (fun i => (singularTwistRetainedCharacterEquiv D Γ τ).symm i |>.property) F =
      (∏ i, (singularTwistRetainedCutoff D Γ τ i : ℂ)) *
        assembledSlowPolynomial (singularTwistRetainedSymbol D Γ τ)
          (singularTwistRetainedCutoff D Γ τ) F ∧
    (∀ i, singularTwistRetainedSymbol D Γ τ i = 0 →
      assembledSlowKernel (singularTwistRetainedSymbol D Γ τ)
          (singularTwistRetainedCutoff D Γ τ) i i = 0 ∧
        assembledSlowPolynomial (singularTwistRetainedSymbol D Γ τ)
            (singularTwistRetainedCutoff D Γ τ) F =
          berezin (Fintype.card (SingularTwistRetainedCharacter D Γ τ))
            (F * bilinearExp (Fintype.card (SingularTwistRetainedCharacter D Γ τ))
              (assembledSlowKernel (singularTwistRetainedSymbol D Γ τ)
                (singularTwistRetainedCutoff D Γ τ)))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro η G
    exact torusFirstStep_singularTwist D (singularTwistTorusMomentum Γ τ η)
      (singularTwistTorusMomentum_mem Γ τ η) G
  · apply Finset.prod_eq_one
    intro η hη
    have hcut : singularTwistTorusCutoff D Γ τ η = 0 :=
      (Finset.mem_filter.mp hη).2
    have hmode := (torusFirstStep_singularTwist D
      (singularTwistTorusMomentum Γ τ η)
      (singularTwistTorusMomentum_mem Γ τ η) (1 : Algebra 1)).1 hcut
    exact hmode.2
  · intro η hμ
    exact singularTwistTorusCutoff_eq_one_of_symbol_eq_zero D Γ τ η hμ
  ·
    let μ := singularTwistRetainedSymbol D Γ τ
    let χ := singularTwistRetainedCutoff D Γ τ
    have hχ : ∀ i, 0 < χ i := by
      intro i
      exact (singularTwistRetainedCharacterEquiv D Γ τ).symm i |>.property
    have hzero : ∀ i, μ i = 0 → χ i = 1 := by
      intro i hμ
      let e := singularTwistRetainedCharacterEquiv D Γ τ
      let η := (e.symm i).val
      have hsymbol : singularTwistTorusSymbol D Γ τ η = 0 := by
        change singularTwistTorusSymbol D Γ τ
          ((singularTwistRetainedCharacterEquiv D Γ τ).symm i).val = 0
        exact hμ
      change singularTwistTorusCutoff D Γ τ η = 1
      exact singularTwistTorusCutoff_eq_one_of_symbol_eq_zero D Γ τ η hsymbol
    exact assembledSlow_mixed_normalization_identity μ χ hχ hzero F
  · intro i hμ
    let μ := singularTwistRetainedSymbol D Γ τ
    let χ := singularTwistRetainedCutoff D Γ τ
    let e := singularTwistRetainedCharacterEquiv D Γ τ
    let η := (e.symm i).val
    have hsymbol : singularTwistTorusSymbol D Γ τ η = 0 := by
      change singularTwistTorusSymbol D Γ τ ((singularTwistRetainedCharacterEquiv D Γ τ).symm i).val = 0
      exact hμ
    have hcut : χ i = 1 := by
      change singularTwistTorusCutoff D Γ τ η = 1
      exact singularTwistTorusCutoff_eq_one_of_symbol_eq_zero D Γ τ η hsymbol
    exact assembledSlow_zeroMode_retained μ χ i hcut hμ F

/-- The finite-family form of the singular-twist step.  It retains all three mode cases from
`torusFirstStep_singularTwist` and adds the normalization identity for an arbitrary polynomial
on the entire retained-mode algebra.  The last identity is conditional only in its
nonsingular branch; a zero mode is covered by the separate unnormalized clause and is never
passed to `gaussianExpectation` (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_singularTwist_finiteAssembly (D : FirstIntegrationCutoff)
    {n : ℕ} (modes : Fin n → ℝ × ℝ)
    (hmodes : ∀ i, modes i ∈ momentumSquare) (F : Algebra n) :
    (∀ i, ∀ G : Algebra 1,
      (finiteTwistedModeCutoff D modes i = 0 →
        finiteTwistedModeSymbol D modes i ≠ 0 ∧
          finiteTwistedModeSymbol D modes i *
            firstIntegrationFastMultiplier D (modes i) = 1) ∧
      (0 < finiteTwistedModeCutoff D modes i →
        finiteTwistedModeCutoff D modes i < 1 →
          finiteTwistedModeSymbol D modes i ≠ 0 ∧
            ∃ hK : Matrix.det (singularTwistSlowKernel
                (finiteTwistedModeSymbol D modes i) (finiteTwistedModeCutoff D modes i)) ≠ 0,
              finiteTwistedModeSymbol D modes i *
                gaussianExpectation
                  (singularTwistSlowKernel
                    (finiteTwistedModeSymbol D modes i) (finiteTwistedModeCutoff D modes i))
                  hK G =
                singularTwistSlowPolynomial (finiteTwistedModeCutoff D modes i)
                  (finiteTwistedModeSymbol D modes i) G) ∧
      (finiteTwistedModeCutoff D modes i = 1 →
        singularTwistSlowKernel
            (finiteTwistedModeSymbol D modes i) (finiteTwistedModeCutoff D modes i) 0 0 =
          finiteTwistedModeSymbol D modes i ∧
        (finiteTwistedModeSymbol D modes i ≠ 0 →
          ∃ hK : Matrix.det (singularTwistSlowKernel
              (finiteTwistedModeSymbol D modes i) (finiteTwistedModeCutoff D modes i)) ≠ 0,
            finiteTwistedModeSymbol D modes i *
              gaussianExpectation
                (singularTwistSlowKernel
                  (finiteTwistedModeSymbol D modes i) (finiteTwistedModeCutoff D modes i))
                hK G =
              singularTwistSlowPolynomial (finiteTwistedModeCutoff D modes i)
                (finiteTwistedModeSymbol D modes i) G) ∧
        (finiteTwistedModeSymbol D modes i = 0 →
          singularTwistSlowPolynomial (finiteTwistedModeCutoff D modes i)
            (finiteTwistedModeSymbol D modes i) G =
            (finiteTwistedModeCutoff D modes i : ℂ) * berezin 1 G))) ∧
    ((∀ i, 0 < finiteTwistedModeCutoff D modes i) →
      (∀ i, finiteTwistedModeSymbol D modes i ≠ 0) →
        ∃ hK : Matrix.det (assembledSlowKernel
            (finiteTwistedModeSymbol D modes) (finiteTwistedModeCutoff D modes)) ≠ 0,
          (∏ i, finiteTwistedModeSymbol D modes i) *
              gaussianExpectation
                (assembledSlowKernel
                  (finiteTwistedModeSymbol D modes) (finiteTwistedModeCutoff D modes)) hK F =
            (∏ i, (finiteTwistedModeCutoff D modes i : ℂ)) *
              assembledSlowPolynomial (finiteTwistedModeSymbol D modes)
                (finiteTwistedModeCutoff D modes) F) ∧
    (∀ i, finiteTwistedModeCutoff D modes i = 1 →
      finiteTwistedModeSymbol D modes i = 0 →
        assembledSlowKernel (finiteTwistedModeSymbol D modes)
            (finiteTwistedModeCutoff D modes) i i = 0 ∧
          assembledSlowPolynomial (finiteTwistedModeSymbol D modes)
              (finiteTwistedModeCutoff D modes) F =
            berezin n (F * bilinearExp n
              (assembledSlowKernel (finiteTwistedModeSymbol D modes)
                (finiteTwistedModeCutoff D modes)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i G
    simpa [finiteTwistedModeSymbol, finiteTwistedModeCutoff] using
      (torusFirstStep_singularTwist D (modes i) (hmodes i) G)
  · intro hχ hμ
    have h := assembledSlow_normalization_identity
      (finiteTwistedModeSymbol D modes) (finiteTwistedModeCutoff D modes)
      hχ hμ F
    have hK : Matrix.det (assembledSlowKernel
        (finiteTwistedModeSymbol D modes) (finiteTwistedModeCutoff D modes)) ≠ 0 := by
      rw [assembledSlowKernel_det]
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      exact div_ne_zero (hμ i) (by exact_mod_cast (ne_of_gt (hχ i)))
    exact ⟨hK, h⟩
  · intro i hχ hμ
    exact assembledSlow_zeroMode_retained
      (finiteTwistedModeSymbol D modes) (finiteTwistedModeCutoff D modes) i hχ hμ F

/-- Every zero eigenvalue on the actual shifted quotient-character spectrum is retained in
the slow polynomial as an unnormalized Berezin integral.  The symbol-zero implication forces
the cutoff to be one, so the diagonal slow quadratic coefficient is zero and no normalized
expectation or division by that eigenvalue occurs (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_zeroMode_unnormalizedSlowIntegral
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (D : FirstIntegrationCutoff)
    (F : Algebra (Fintype.card (SingularTwistRetainedCharacter D Γ τ))) :
    ∀ i, singularTwistRetainedSymbol D Γ τ i = 0 →
      assembledSlowKernel (singularTwistRetainedSymbol D Γ τ)
          (singularTwistRetainedCutoff D Γ τ) i i = 0 ∧
        assembledSlowPolynomial (singularTwistRetainedSymbol D Γ τ)
            (singularTwistRetainedCutoff D Γ τ) F =
          berezin (Fintype.card (SingularTwistRetainedCharacter D Γ τ))
            (F * bilinearExp (Fintype.card (SingularTwistRetainedCharacter D Γ τ))
              (assembledSlowKernel (singularTwistRetainedSymbol D Γ τ)
                (singularTwistRetainedCutoff D Γ τ))) := by
  have hassembly := torusFirstStep_singularTwist_quotientAssembly Γ τ hτ D F
  exact hassembly.2.2.2.2

/-!
## Finite quotient mode-assembly helper

This is the algebraic finite-mode helper. The node-facing declaration that also connects these
mode cases and zero-mode retention to the actual torus `rgBerezin` integrand is
`torusFirstStep_singularTwist_actual_rgBerezin` in `TorusFirstStepModeSplit.lean`.

### Lean statement (verbatim):

```lean
theorem torusFirstStep_singularTwist_quotientAssembly
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (_hτ : ∀ x, ‖τ x‖ = 1)
    (D : FirstIntegrationCutoff)
    (F : Algebra (Fintype.card (SingularTwistRetainedCharacter D Γ τ))) :
    (∀ η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
      SingularTwistModeLaw D (singularTwistTorusMomentum Γ τ η)
        (singularTwistTorusMomentum_mem Γ τ η)) ∧
    (∏ η ∈ singularTwistFastCharacters D Γ τ,
      singularTwistTorusSymbol D Γ τ η *
        firstIntegrationFastMultiplier D (singularTwistTorusMomentum Γ τ η) = 1) ∧
    (∀ η : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
      singularTwistTorusSymbol D Γ τ η = 0 →
        singularTwistTorusCutoff D Γ τ η = 1) ∧
    (∏ i ∈ assembledSlowNonsingularModes (singularTwistRetainedSymbol D Γ τ),
        singularTwistRetainedSymbol D Γ τ i) *
        assembledSlowMixedExpectation (singularTwistRetainedSymbol D Γ τ)
          (singularTwistRetainedCutoff D Γ τ)
          (fun i => (singularTwistRetainedCharacterEquiv D Γ τ).symm i |>.property) F =
      (∏ i, (singularTwistRetainedCutoff D Γ τ i : ℂ)) *
        assembledSlowPolynomial (singularTwistRetainedSymbol D Γ τ)
          (singularTwistRetainedCutoff D Γ τ) F ∧
    (∀ i, singularTwistRetainedSymbol D Γ τ i = 0 →
      assembledSlowKernel (singularTwistRetainedSymbol D Γ τ)
          (singularTwistRetainedCutoff D Γ τ) i i = 0 ∧
        assembledSlowPolynomial (singularTwistRetainedSymbol D Γ τ)
            (singularTwistRetainedCutoff D Γ τ) F =
          berezin (Fintype.card (SingularTwistRetainedCharacter D Γ τ))
            (F * bilinearExp (Fintype.card (SingularTwistRetainedCharacter D Γ τ))
              (assembledSlowKernel (singularTwistRetainedSymbol D Γ τ)
                (singularTwistRetainedCutoff D Γ τ))))
```

- Source hypotheses: no analytic hypotheses are added. `Γ` has a finite quotient, and `_hτ`
  gives the unitary lattice twist.
- Source quantifier, modes: every character of `(ℤ × ℤ) ⧸ Γ`, shifted to its Brillouin
  representative; the positive-cutoff subfamily indexes all retained Grassmann coordinates.
- Source quantifier, polynomial: `F` ranges over the full retained-mode algebra, including
  polynomials that couple distinct modes.
- Source conclusion, mode cases: `SingularTwistModeLaw` is the three-case result at each
  shifted mode (`χ=0`, `0<χ<1`, and `χ=1`).
- Source conclusion, fast modes: the finite product over zero-cutoff characters has fast
  covariance normalization one.
- Source conclusion, zero modes: every symbol zero has cutoff one; on the retained carrier its
  slow diagonal entry is zero and the polynomial stays an unnormalized Berezin integral.
- Source conclusion, normalization: modes with nonzero symbol contribute their original
  normalization, while zero-symbol modes have cutoff one and remain in the unnormalized slow
  polynomial; the mixed identity avoids dividing by a zero symbol.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`]; graph node
  `thm:torus-first-step#singular-twist`.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`]; graph node
  `thm:torus-first-step#singular-twist`.
-/

/-!
## Zero modes remain in the unnormalized slow integral

Lean statement (verbatim):

```lean
theorem torusFirstStep_zeroMode_unnormalizedSlowIntegral
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (D : FirstIntegrationCutoff)
    (F : Algebra (Fintype.card (SingularTwistRetainedCharacter D Γ τ))) :
    ∀ i, singularTwistRetainedSymbol D Γ τ i = 0 →
      assembledSlowKernel (singularTwistRetainedSymbol D Γ τ)
          (singularTwistRetainedCutoff D Γ τ) i i = 0 ∧
        assembledSlowPolynomial (singularTwistRetainedSymbol D Γ τ)
            (singularTwistRetainedCutoff D Γ τ) F =
          berezin (Fintype.card (SingularTwistRetainedCharacter D Γ τ))
            (F * bilinearExp (Fintype.card (SingularTwistRetainedCharacter D Γ τ))
              (assembledSlowKernel (singularTwistRetainedSymbol D Γ τ)
                (singularTwistRetainedCutoff D Γ τ)))
```

- Torus and twist: `Γ`, its finite quotient, and the unitary twist `τ` occur in the actual
  shifted-character spectrum; `hτ` is exactly the unit-modulus condition.
- Cutoff and polynomial: `D` is the source first-integration cutoff; `F` is arbitrary on
  the complete retained-character Grassmann algebra.
- Mode quantifier: `∀ i` ranges over every retained character through
  `singularTwistRetainedSymbol`.
- Zero-mode clause: `singularTwistRetainedSymbol ... i = 0` is the antecedent of the sole
  implication; the proof derives cutoff one from the two-zero characterization.
- Matrix clause: the first conjunct says the diagonal slow quadratic coefficient vanishes.
- Integral clause: the second conjunct is the unnormalized Berezin integral itself; no
  normalized expectation or division by the zero symbol occurs.
- Source: Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG

end
