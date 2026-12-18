-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
public import TiltedIsing.Impl.RG.ExactSlowQuadraticIdentity
public import TiltedIsing.Impl.RG.MovingFastCovariance

/-!
# Finite Gaussian reorganization for moving slow modes

The modewise identity and determinant compensation in
the proof of Lemma 5.27 [`lem:moving-first-integration`].  The finite slow-mode algebra uses
the repository's exterior-algebra Berezin carrier and its `det K`
normalization.  The separate dominated limit of the first-step bulk
kernels remains the `thm:bulk-first-step#window-limit` dependency.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann

/-- The inverse covariance kernel `μ/χ` on the finite carrier of retained slow modes. -/
noncomputable def movingSlowQuadraticKernel {n : ℕ}
    (u χ : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => u i / χ i)

/-- The quadratic kernel of the compensating interaction on the retained modes. -/
noncomputable def movingSlowJetKernel {n : ℕ}
    (J : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal J

/-- The normalized Gaussian Berezin density in the source convention
`e^(ψ_b K ψ_w) / det K`, paired with an arbitrary interaction insertion. -/
noncomputable def movingSlowGaussianDensity {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (F : Algebra n) : ℂ :=
  berezin n (F * bilinearExp n K) / Matrix.det K

/-- The modewise identity `μ/χ = J + D/χ` gives the equality of the
finite quadratic kernels. -/
theorem movingSlowQuadraticKernel_eq_jet_add_dressed {n : ℕ}
    (μ D χ J : Fin n → ℂ)
    (hχ : ∀ i, χ i ≠ 0)
    (hmode : ∀ i, μ i - D i = χ i * J i) :
    movingSlowQuadraticKernel μ χ =
      movingSlowJetKernel J + movingSlowQuadraticKernel D χ := by
  ext i j
  by_cases hij : i = j
  · subst j
    have hμ : μ i = D i + χ i * J i := by linear_combination hmode i
    simpa [movingSlowQuadraticKernel, movingSlowJetKernel] using
      (show μ i / χ i = J i + D i / χ i by
        rw [hμ]
        field_simp [hχ i]
        ring)
  · simp [movingSlowQuadraticKernel, movingSlowJetKernel, hij]

/-- The unnormalized Grassmann integral is exactly reorganized by inserting
the compensating jet.  This identity has no determinant nonvanishing
hypothesis, so it also applies when an individual mode is singular. -/
theorem movingSlowGaussian_unnormalized_reorganization {n : ℕ}
    (μ D χ J : Fin n → ℂ)
    (hχ : ∀ i, χ i ≠ 0)
    (hmode : ∀ i, μ i - D i = χ i * J i)
    (F : Algebra n) :
    berezin n (F * bilinearExp n (movingSlowQuadraticKernel μ χ)) =
      berezin n ((F * bilinearExp n (movingSlowJetKernel J)) *
        bilinearExp n (movingSlowQuadraticKernel D χ)) := by
  have hK := movingSlowQuadraticKernel_eq_jet_add_dressed μ D χ J hχ hmode
  rw [hK, TiltedIsing.Impl.Dimers.bipartiteBilinearExp_add]
  congr 1
  exact (mul_assoc F _ _).symm

/-- On nonsingular retained modes, the ratio of normalized Gaussian
densities is the retained determinant factor times the dressed density
with the compensating interaction inserted. -/
theorem movingSlowGaussian_reorganization {n : ℕ}
    (μ D χ J : Fin n → ℂ)
    (hχ : ∀ i, χ i ≠ 0)
    (hmode : ∀ i, μ i - D i = χ i * J i)
    (hμ : Matrix.det (movingSlowQuadraticKernel μ χ) ≠ 0)
    (hD : Matrix.det (movingSlowQuadraticKernel D χ) ≠ 0)
    (F : Algebra n) :
    movingSlowGaussianDensity (movingSlowQuadraticKernel μ χ) F =
      (Matrix.det (movingSlowQuadraticKernel D χ) /
        Matrix.det (movingSlowQuadraticKernel μ χ)) *
        movingSlowGaussianDensity (movingSlowQuadraticKernel D χ)
          (F * bilinearExp n (movingSlowJetKernel J)) := by
  unfold movingSlowGaussianDensity
  rw [movingSlowGaussian_unnormalized_reorganization μ D χ J hχ hmode F]
  field_simp [hμ, hD]

/-- For diagonal finite Fourier kernels, the retained determinant factor is
the product of the modewise ratios `D/μ`. -/
theorem movingSlowGaussian_determinantRatio {n : ℕ}
    (μ D χ : Fin n → ℂ)
    (hμ : ∀ i, μ i ≠ 0) (hχ : ∀ i, χ i ≠ 0) :
    Matrix.det (movingSlowQuadraticKernel D χ) /
        Matrix.det (movingSlowQuadraticKernel μ χ) =
      ∏ i, D i / μ i := by
  have hχprod : (∏ i, χ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro i hi
    exact hχ i)
  have hμprod : (∏ i, μ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by
    intro i hi
    exact hμ i)
  unfold movingSlowQuadraticKernel
  simp only [Matrix.det_diagonal, Finset.prod_div_distrib]
  field_simp [hχprod, hμprod]

/-- A zero cutoff mode is unchanged by the dressed dispersion and therefore
contributes no slow determinant factor. -/
theorem movingSlowZeroCutoff_dispersion_eq {n : ℕ}
    (μ D χ J : Fin n → ℂ)
    (hmode : ∀ i, μ i - D i = χ i * J i) :
    ∀ i, χ i = 0 → D i = μ i := by
  intro i hχ
  have h := hmode i
  simp [hχ] at h
  exact (sub_eq_zero.mp h).symm

/-- The physical dispersion setup supplies the modewise identity used by
the finite Gaussian reorganization on either local Fermi chart. -/
theorem movingFirstIntegration_physicalModeIdentity
    (P : PhysicalDispersionSetup) (ω : Fin 2) (q : ℝ × ℝ)
    (hq : q ∈ physicalDispersionLocalChart P ω)
    (hχ : 0 < physicalDispersionAdaptedCutoff P q) :
    P.mu (physicalDispersionPointCoordinates P ω + q) /
        (physicalDispersionAdaptedCutoff P q : ℂ) =
      physicalDressedDispersion P (physicalDispersionPointCoordinates P ω + q) /
        (physicalDispersionAdaptedCutoff P q : ℂ) +
          physicalDispersionChartJet P ω q :=
  exactSlowQuadraticIdentity_sourceFormula P ω q hq hχ

/-- The moving fast covariance obeys the exact multiplier identity
`μ ĝ_f,y = 1-X_y` wherever the bare symbol is nonzero. -/
theorem movingFirstIntegration_fastCovariance_multiplierIdentity
    (P : PhysicalDispersionSetup) (k : ℝ × ℝ) (hμ : P.mu k ≠ 0) :
    P.mu k * movingFastCovarianceSymbol P k =
      1 - (physicalDispersionCutoff P k : ℂ) := by
  rw [movingFastCovariance_sourceFormula P k hμ]
  field_simp [hμ]

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `movingSlowGaussian_reorganization`

Lean statement, verbatim:

```lean
theorem movingSlowGaussian_reorganization {n : ℕ}
    (μ D χ J : Fin n → ℂ)
    (hχ : ∀ i, χ i ≠ 0)
    (hmode : ∀ i, μ i - D i = χ i * J i)
    (hμ : Matrix.det (movingSlowQuadraticKernel μ χ) ≠ 0)
    (hD : Matrix.det (movingSlowQuadraticKernel D χ) ≠ 0)
    (F : Algebra n) :
    movingSlowGaussianDensity (movingSlowQuadraticKernel μ χ) F =
      (Matrix.det (movingSlowQuadraticKernel D χ) /
        Matrix.det (movingSlowQuadraticKernel μ χ)) *
        movingSlowGaussianDensity (movingSlowQuadraticKernel D χ)
          (F * bilinearExp n (movingSlowJetKernel J))
```

- Finite Fourier grid: `Fin n` is the finite carrier of retained slow modes.
- Bare and dressed inverse covariances: `μ/χ` and `D/χ` are the diagonal entries of
  `movingSlowQuadraticKernel`.
- Compensating interaction: `J` is the diagonal kernel `movingSlowJetKernel J`, whose
  Grassmann quadratic form is the source's `Σ ψ_b J ψ_w` term.
- Modewise identity: `hmode` is `μ-D=χJ` on every retained mode; the derived kernel equality
  is `movingSlowQuadraticKernel_eq_jet_add_dressed`.
- Source normalization: `movingSlowGaussianDensity` is the repository's Berezin integral
  `berezin (F * bilinearExp K)` divided by `det K`, in the `e^(ψ_b K ψ_w)/det K` convention.
- Nonzero modes: `hχ`, `hμ`, and `hD` are exactly the restrictions to the nonsingular retained
  modes required to form the normalized densities and ratios.
- Determinant retention: the prefactor is the exact ratio `det(D/χ)/det(μ/χ)`; for diagonal
  kernels, `movingSlowGaussian_determinantRatio` rewrites it as `∏ D_i/μ_i`.
- Singular modes: `movingSlowGaussian_unnormalized_reorganization` proves the integral identity
  without determinant hypotheses; `movingSlowZeroCutoff_dispersion_eq` shows inactive modes
  (`χ=0`) have `D=μ` and contribute factor one.
- Physical chart adapter: `movingFirstIntegration_physicalModeIdentity` specializes the
  repository's `PhysicalDispersionSetup` to the exact source identity at eq. (5.25) [`eq:exact-slow-quadratic-identity`].
- Moving fast covariance: `movingFirstIntegration_fastCovariance_multiplierIdentity` proves
  the exact `μ ĝ_f,y=1-X_y` multiplier identity used in the proof of Lemma 5.27 [`lem:moving-first-integration`], on the nonzero bare-symbol
  domain required by the quotient convention.
- Remaining graph clause: the dominated limit of the bulk first-step kernels is a separate
  `thm:bulk-first-step#window-limit` obligation and is not asserted by this finite algebra
  helper.
- Source: the proof of Lemma 5.27 [`lem:moving-first-integration`].
-/

