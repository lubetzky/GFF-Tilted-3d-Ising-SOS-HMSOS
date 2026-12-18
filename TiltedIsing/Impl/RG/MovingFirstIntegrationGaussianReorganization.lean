-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussian
public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastRegularity

/-!
# Gaussian reorganization in the moving first integration

This is the finite Fourier-mode algebra helper for the proof of Lemma 5.27 [`lem:moving-first-integration`].
The proof keeps the unnormalized Berezin identity available when a bare or dressed
quadratic kernel is singular, and states normalized densities only on their
nonvanishing domain. It does not claim the separate moving-cutoff
window-limit clause of the graph node.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann

/-- A physical momentum on one of the two moving Fermi charts. -/
@[expose] noncomputable def movingSlowPhysicalModeMomentum
    (P : PhysicalDispersionSetup) (ω : Fin 2) (q : ℝ × ℝ) : ℝ × ℝ :=
  physicalDispersionPointCoordinates P ω + q

/-- Bare physical symbol at a slow chart mode. -/
@[expose] noncomputable def movingSlowPhysicalModeBareSymbol
    (P : PhysicalDispersionSetup) (ω : Fin 2) (q : ℝ × ℝ) : ℂ :=
  P.mu (movingSlowPhysicalModeMomentum P ω q)

/-- Dressed physical symbol at a slow chart mode. -/
@[expose] noncomputable def movingSlowPhysicalModeDressedSymbol
    (P : PhysicalDispersionSetup) (ω : Fin 2) (q : ℝ × ℝ) : ℂ :=
  physicalDressedDispersion P (movingSlowPhysicalModeMomentum P ω q)

/-- Compensating physical jet at a slow chart mode. -/
@[expose] def movingSlowPhysicalModeJet
    (P : PhysicalDispersionSetup) (ω : Fin 2) (q : ℝ × ℝ) : ℂ :=
  physicalDispersionChartJet P ω q

/-- The adapted slow cutoff at a slow chart mode. -/
@[expose] noncomputable def movingSlowPhysicalModeCutoff
    (P : PhysicalDispersionSetup) (q : ℝ × ℝ) : ℝ :=
  physicalDispersionAdaptedCutoff P q

/-- On a local Fermi chart the full moving cutoff is exactly the one-chart
cutoff. The second chart term vanishes by the chart condition
(the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem movingSlowPhysicalMode_cutoff_eq
    (P : PhysicalDispersionSetup) (ω : Fin 2) (q : ℝ × ℝ)
    (hq : q ∈ physicalDispersionLocalChart P ω) :
    physicalDispersionCutoff P (movingSlowPhysicalModeMomentum P ω q) =
      movingSlowPhysicalModeCutoff P q := by
  rcases hq with ⟨hsame, hother⟩
  fin_cases ω
  · change physicalTorusChartDifference
      (physicalDispersionPointCoordinates P 0 + q)
      (physicalDispersionPointCoordinates P 0) = q at hsame
    change physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference
        (physicalDispersionPointCoordinates P 0 + q)
        (physicalDispersionPointCoordinates P 1)) = 0 at hother
    unfold physicalDispersionCutoff movingSlowPhysicalModeMomentum
    simp [physicalDispersionPointCoordinates, physicalDispersionPoint,
      physicalDispersionPlusPoint] at hsame hother ⊢
    rw [hsame, hother]
    simp [movingSlowPhysicalModeCutoff]
  · change physicalTorusChartDifference
      (physicalDispersionPointCoordinates P 1 + q)
      (physicalDispersionPointCoordinates P 1) = q at hsame
    change physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference
        (physicalDispersionPointCoordinates P 1 + q)
        (physicalDispersionPointCoordinates P 0)) = 0 at hother
    unfold physicalDispersionCutoff movingSlowPhysicalModeMomentum
    simp [physicalDispersionPointCoordinates, physicalDispersionPoint,
      physicalDispersionPlusPoint] at hsame hother ⊢
    rw [hsame, hother]
    simp [movingSlowPhysicalModeCutoff]

/-- Given the source nonnegativity of the radial cutoff, a zero moving
cutoff leaves the dressed dispersion equal to the bare dispersion
(the proof of Lemma 5.27 [`lem:moving-first-integration`]). This is a conditional helper: the generic physical
setup intentionally does not carry cutoff nonnegativity as a field. -/
theorem physicalDressedDispersion_eq_mu_of_cutoff_zero_of_nonneg
    (P : PhysicalDispersionSetup) (hchi : ∀ q, 0 ≤ P.chi q) (k : ℝ × ℝ)
    (hX : physicalDispersionCutoff P k = 0) :
    physicalDressedDispersion P k = P.mu k := by
  let qPlus := physicalTorusChartDifference k
    (Complex.re (physicalDispersionPoint P 0), Complex.im (physicalDispersionPoint P 0))
  let qMinus := physicalTorusChartDifference k
    (Complex.re (physicalDispersionPoint P 1), Complex.im (physicalDispersionPoint P 1))
  have hPlus : 0 ≤ physicalDispersionAdaptedCutoff P qPlus := hchi _
  have hMinus : 0 ≤ physicalDispersionAdaptedCutoff P qMinus := hchi _
  have hsum : physicalDispersionAdaptedCutoff P qPlus +
      physicalDispersionAdaptedCutoff P qMinus = 0 := by
    simpa [qPlus, qMinus, physicalDispersionCutoff] using hX
  have hPlusZero : physicalDispersionAdaptedCutoff P qPlus = 0 := by linarith
  have hMinusZero : physicalDispersionAdaptedCutoff P qMinus = 0 := by linarith
  unfold physicalDressedDispersion
  rw [show physicalTorusChartDifference k
        (Complex.re (physicalDispersionPoint P 0), Complex.im (physicalDispersionPoint P 0)) = qPlus from rfl,
      show physicalTorusChartDifference k
        (Complex.re (physicalDispersionPoint P 1), Complex.im (physicalDispersionPoint P 1)) = qMinus from rfl,
      hPlusZero, hMinusZero]
  simp

/-- `lem:moving-first-integration#gaussian-reorganization`
(the proof of Lemma 5.27 [`lem:moving-first-integration`]). On the retained slow Fourier modes the inverse covariance
identity gives the exact compensating interaction, with the determinant ratio
retained in the normalized formula. The unnormalized identity has no determinant
nonvanishing assumptions and therefore also covers singular bare or dressed
quadratic kernels. Modes omitted by a zero cutoff are unchanged by the dressing. -/
theorem movingFirstIntegrationGaussianReorganization_algebraCore {n : ℕ}
    (μ D J : Fin n → ℂ) (χ : Fin n → ℝ)
    (hχ : ∀ i, 0 < χ i)
    (hmode : ∀ i, μ i - D i = (χ i : ℂ) * J i)
    (F : Algebra n) :
    berezin n (F * bilinearExp n (movingSlowQuadraticKernel μ (fun i => (χ i : ℂ)))) =
        berezin n ((F * bilinearExp n (movingSlowJetKernel J)) *
          bilinearExp n (movingSlowQuadraticKernel D (fun i => (χ i : ℂ)))) ∧
      (∀ (hμ : Matrix.det (movingSlowQuadraticKernel μ (fun i => (χ i : ℂ))) ≠ 0)
          (hD : Matrix.det (movingSlowQuadraticKernel D (fun i => (χ i : ℂ))) ≠ 0),
        movingSlowGaussianDensity (movingSlowQuadraticKernel μ (fun i => (χ i : ℂ))) F =
          (Matrix.det (movingSlowQuadraticKernel D (fun i => (χ i : ℂ))) /
            Matrix.det (movingSlowQuadraticKernel μ (fun i => (χ i : ℂ)))) *
            movingSlowGaussianDensity (movingSlowQuadraticKernel D (fun i => (χ i : ℂ)))
              (F * bilinearExp n (movingSlowJetKernel J)) ∧
        Matrix.det (movingSlowQuadraticKernel D (fun i => (χ i : ℂ))) /
            Matrix.det (movingSlowQuadraticKernel μ (fun i => (χ i : ℂ))) = ∏ i, D i / μ i) := by
  have hχc : ∀ i, (χ i : ℂ) ≠ 0 := fun i => by exact_mod_cast (ne_of_gt (hχ i))
  refine ⟨movingSlowGaussian_unnormalized_reorganization μ D (fun i => (χ i : ℂ)) J
    hχc hmode F, ?_⟩
  intro hμ hD
  have hprod : (∏ i, μ i / (χ i : ℂ)) ≠ 0 := by
    simpa [movingSlowQuadraticKernel, Matrix.det_diagonal] using hμ
  have hμmode : ∀ i, μ i ≠ 0 := by
    intro i hzero
    apply hprod
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [hzero]
  exact ⟨movingSlowGaussian_reorganization μ D (fun i => (χ i : ℂ)) J
      hχc hmode hμ hD F,
    movingSlowGaussian_determinantRatio μ D (fun i => (χ i : ℂ)) hμmode hχc⟩

/-- The chart version of the modewise quadratic identity used in the same
reorganization step (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem movingFirstIntegrationGaussianReorganization_chartIdentity
    (P : PhysicalDispersionSetup) (ω : Fin 2) (q : ℝ × ℝ)
    (hq : q ∈ physicalDispersionLocalChart P ω)
    (hχ : 0 < physicalDispersionAdaptedCutoff P q) :
    P.mu (physicalDispersionPointCoordinates P ω + q) /
        (physicalDispersionAdaptedCutoff P q : ℂ) =
      physicalDressedDispersion P (physicalDispersionPointCoordinates P ω + q) /
        (physicalDispersionAdaptedCutoff P q : ℂ) +
          physicalDispersionChartJet P ω q :=
  movingFirstIntegration_physicalModeIdentity P ω q hq hχ

/-- The actual moving fast multiplier satisfies the source identity on the
whole momentum torus, including bare zeros. At a bare zero, periodicity and
the paired cutoff plateau give `X_y = 1`, while the covariance is defined by
its continuous zero extension (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem movingFirstIntegration_fastCovariance_fullMultiplierIdentity
    (source : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter source.toSmall.s₀.1 source.toSmall.bStar)
    (k : ℝ × ℝ) :
    let P := sourceFastSetup source y
    P.mu k * movingFastCovarianceSymbol P k =
      1 - (physicalDispersionCutoff P k : ℂ) := by
  let P := sourceFastSetup source y
  by_cases hμ : P.mu k ≠ 0
  · exact movingFirstIntegration_fastCovariance_multiplierIdentity P k hμ
  · have hμzero : P.mu k = 0 := not_ne_iff.mp hμ
    have hmap : P.mu k = source.source.chart.D.μ (physicalPlaneToComplex k) := by
      rfl
    have hbare : source.source.chart.D.μ (physicalPlaneToComplex k) = 0 := by
      rw [← hmap]
      exact hμzero
    rcases (source.source.bareMomentumZeros k).mp hbare with hplus | hminus
    · obtain ⟨m, n, hposition⟩ := hplus
      have hcut : physicalDispersionCutoff P k = 1 := by
        rw [hposition, physicalDispersionCutoff_periodic]
        exact source.bareZeros_in_cutoffPlateau y |>.1
      simp [movingFastCovarianceSymbol, P, hμzero, hcut]
    · obtain ⟨m, n, hposition⟩ := hminus
      have hcut : physicalDispersionCutoff P k = 1 := by
        rw [hposition, physicalDispersionCutoff_periodic]
        exact source.bareZeros_in_cutoffPlateau y |>.2
      simp [movingFastCovarianceSymbol, P, hμzero, hcut]

/-- `lem:moving-first-integration#gaussian-reorganization`
(the proof of Lemma 5.27 [`lem:moving-first-integration`]), specialized to the actual moving
physical covariance on a finite retained Fourier grid. The physical chart
identity supplies the quadratic-kernel relation, and the normalized formula
retains the exact determinant ratio. The unnormalized identity also covers
singular bare or dressed kernels. -/
theorem movingFirstIntegrationGaussianReorganization_physicalAlgebraHelper {n : ℕ}
    (source : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter source.toSmall.s₀.1 source.toSmall.bStar)
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ)
    (hchart : ∀ i, q i ∈ physicalDispersionLocalChart (sourceFastSetup source y) (ω i))
    (hpositive : ∀ i, 0 < movingSlowPhysicalModeCutoff (sourceFastSetup source y) (q i))
    (interaction : Algebra n) :
    let P := sourceFastSetup source y
    berezin n (interaction * bilinearExp n
        (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) =
      berezin n ((interaction * bilinearExp n
          (movingSlowJetKernel (fun i => movingSlowPhysicalModeJet P (ω i) (q i)))) *
        bilinearExp n
          (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) ∧
    (∀ (hμ : Matrix.det (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) ≠ 0)
        (hD : Matrix.det (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) ≠ 0),
      movingSlowGaussianDensity (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) interaction =
        (Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) /
          Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) *
          movingSlowGaussianDensity (movingSlowQuadraticKernel
              (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
              (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))
            (interaction * bilinearExp n
              (movingSlowJetKernel (fun i => movingSlowPhysicalModeJet P (ω i) (q i)))) ∧
        Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) /
          Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) =
          ∏ i, movingSlowPhysicalModeDressedSymbol P (ω i) (q i) /
            movingSlowPhysicalModeBareSymbol P (ω i) (q i)) ∧
    (∀ i, physicalDispersionCutoff P
        (movingSlowPhysicalModeMomentum P (ω i) (q i)) =
          movingSlowPhysicalModeCutoff P (q i) ∧
      movingSlowPhysicalModeBareSymbol P (ω i) (q i) /
          (movingSlowPhysicalModeCutoff P (q i) : ℂ) =
        movingSlowPhysicalModeDressedSymbol P (ω i) (q i) /
              (movingSlowPhysicalModeCutoff P (q i) : ℂ) +
          movingSlowPhysicalModeJet P (ω i) (q i)) ∧
    (∀ k, physicalDispersionCutoff P k = 0 →
      physicalDressedDispersion P k = P.mu k) := by
  let P := sourceFastSetup source y
  let μ : Fin n → ℂ := fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i)
  let D : Fin n → ℂ := fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i)
  let J : Fin n → ℂ := fun i => movingSlowPhysicalModeJet P (ω i) (q i)
  let χ : Fin n → ℝ := fun i => movingSlowPhysicalModeCutoff P (q i)
  have hmode : ∀ i, μ i - D i = (χ i : ℂ) * J i := by
    intro i
    simpa [μ, D, J, χ, movingSlowPhysicalModeBareSymbol,
      movingSlowPhysicalModeDressedSymbol, movingSlowPhysicalModeJet,
      movingSlowPhysicalModeCutoff, movingSlowPhysicalModeMomentum] using
      physicalDressedDispersion_chartFactorization P (ω i) (q i) (hchart i)
  have halgebra := movingFirstIntegrationGaussianReorganization_algebraCore
    μ D J χ hpositive hmode interaction
  have hcutoffNonneg : ∀ r, 0 ≤ P.chi r := by
    intro r
    change 0 ≤ source.source.chart.chi r
    by_cases hlarge : 2 ≤ momentumNorm r
    · rw [source.source.chart.chi_zero r hlarge]
    · have hlt : momentumNorm r < 2 := lt_of_not_ge hlarge
      have horder : momentumNorm r ≤ momentumNorm (2, 0) := by
        rw [show momentumNorm (2, 0) = 2 by norm_num [momentumNorm]]
        exact le_of_lt hlt
      have hmono := source.source.cutoffAntitone r (2, 0) horder
      rw [source.source.chart.chi_zero (2, 0) (by norm_num [momentumNorm])] at hmono
      exact hmono
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [μ, D, J, χ] using halgebra.1
  · intro hμ hD
    obtain ⟨hdensity, hratio⟩ := halgebra.2 hμ hD
    exact ⟨by simpa [μ, D, J, χ] using hdensity,
      by simpa [μ, D, χ] using hratio⟩
  · intro i
    exact ⟨movingSlowPhysicalMode_cutoff_eq P (ω i) (q i) (hchart i),
      exactSlowQuadraticIdentity_sourceFormula P (ω i) (q i) (hchart i) (hpositive i)⟩
  · intro k hzero
    exact physicalDressedDispersion_eq_mu_of_cutoff_zero_of_nonneg P
      hcutoffNonneg k hzero

/-- `eq:physical-compensating-term` (eq. (5.24) [`eq:physical-compensating-term`]), on a finite retained
Fourier grid. Replacing the bare slow inverse covariance by the dressed one
changes its quadratic kernel by exactly the Fourier multiplier
`J_{y,ω}`. The diagonal matrix `movingSlowJetKernel` is the finite-grid
quadratic form represented in position space by
`Σ_{ω,x} ψ_{b,ω}(x) J_{y,ω}(-i∇) ψ_{w,ω}(x)`. -/
theorem physicalCompensatingTerm_node {n : ℕ}
    (source : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter source.toSmall.s₀.1 source.toSmall.bStar)
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ)
    (hchart : ∀ i, q i ∈ physicalDispersionLocalChart (sourceFastSetup source y) (ω i))
    (hpositive : ∀ i, 0 < movingSlowPhysicalModeCutoff (sourceFastSetup source y) (q i)) :
    let P := sourceFastSetup source y
    movingSlowQuadraticKernel
        (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
        (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)) =
      movingSlowJetKernel (fun i => movingSlowPhysicalModeJet P (ω i) (q i)) +
        movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)) ∧
    ∀ interaction : Algebra n,
    berezin n (interaction * bilinearExp n
        (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) =
      berezin n ((interaction * bilinearExp n
          (movingSlowJetKernel (fun i => movingSlowPhysicalModeJet P (ω i) (q i)))) *
        bilinearExp n
          (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) ∧
    (∀ (hμ : Matrix.det (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) ≠ 0)
        (hD : Matrix.det (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) ≠ 0),
      movingSlowGaussianDensity (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) interaction =
        (Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) /
          Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) *
          movingSlowGaussianDensity (movingSlowQuadraticKernel
              (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
              (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))
            (interaction * bilinearExp n
              (movingSlowJetKernel (fun i => movingSlowPhysicalModeJet P (ω i) (q i)))) ∧
        Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) /
          Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) =
          ∏ i, movingSlowPhysicalModeDressedSymbol P (ω i) (q i) /
            movingSlowPhysicalModeBareSymbol P (ω i) (q i)) := by
  let P := sourceFastSetup source y
  let μ : Fin n → ℂ := fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i)
  let D : Fin n → ℂ := fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i)
  let J : Fin n → ℂ := fun i => movingSlowPhysicalModeJet P (ω i) (q i)
  let χ : Fin n → ℂ := fun i => movingSlowPhysicalModeCutoff P (q i)
  have hmode : ∀ i, μ i - D i = χ i * J i := by
    intro i
    simpa [μ, D, J, χ, movingSlowPhysicalModeBareSymbol,
      movingSlowPhysicalModeDressedSymbol, movingSlowPhysicalModeJet,
      movingSlowPhysicalModeCutoff, movingSlowPhysicalModeMomentum] using
      physicalDressedDispersion_chartFactorization P (ω i) (q i) (hchart i)
  have hχ : ∀ i, χ i ≠ 0 := by
    intro i
    change (movingSlowPhysicalModeCutoff P (q i) : ℂ) ≠ 0
    exact_mod_cast ne_of_gt (hpositive i)
  refine ⟨?_, ?_⟩
  · simpa [μ, D, J, χ] using
      movingSlowQuadraticKernel_eq_jet_add_dressed μ D χ J
        hχ hmode

  · intro interaction
    have h := movingFirstIntegrationGaussianReorganization_physicalAlgebraHelper
      source y ω q hchart hpositive interaction
    exact ⟨h.1, h.2.1⟩

end TiltedIsing.Impl.RG

/-!
## Helper statement — finite Gaussian algebra core

Lean statement, verbatim:

```lean
theorem movingFirstIntegrationGaussianReorganization_algebraCore {n: ℕ}
 (μ D J: Fin n → ℂ) (χ : Fin n → ℝ)
 (hχ : ∀ i, 0 < χ i)
 (hmode: ∀ i, μ i - D i = (χ i: ℂ) * J i)
 (F: Algebra n):
 berezin n (F * bilinearExp n (movingSlowQuadraticKernel μ (fun i => (χ i: ℂ)))) =
 berezin n ((F * bilinearExp n (movingSlowJetKernel J)) *
 bilinearExp n (movingSlowQuadraticKernel D (fun i => (χ i: ℂ)))) ∧
 (∀ (hμ : Matrix.det (movingSlowQuadraticKernel μ (fun i => (χ i: ℂ))) ≠ 0)
 (hD: Matrix.det (movingSlowQuadraticKernel D (fun i => (χ i: ℂ))) ≠ 0),
 movingSlowGaussianDensity (movingSlowQuadraticKernel μ (fun i => (χ i: ℂ))) F =
 (Matrix.det (movingSlowQuadraticKernel D (fun i => (χ i: ℂ))) /
 Matrix.det (movingSlowQuadraticKernel μ (fun i => (χ i: ℂ)))) *
 movingSlowGaussianDensity (movingSlowQuadraticKernel D (fun i => (χ i: ℂ)))
 (F * bilinearExp n (movingSlowJetKernel J)) ∧
 Matrix.det (movingSlowQuadraticKernel D (fun i => (χ i: ℂ))) /
 Matrix.det (movingSlowQuadraticKernel μ (fun i => (χ i: ℂ))) = ∏ i, D i / μ i)
```

- Finite Fourier grid and interaction insertion: `n: ℕ` and `F: Algebra n`.
- Retained slow modes: `Fin n`; `hχ` says each retained cutoff value is positive/nonzero.
- Exact quadratic identity: `hmode` is `μ-D=χJ` modewise, the identity furnished by
 `eq:physical-dispersion` on the chart.
- Compensating interaction: the left-to-right insertion of `movingSlowJetKernel J` in the
 unnormalized Berezin identity.
- Singular bare or dressed kernels: the first conjunct uses the unnormalized integral and
 requires no determinant nonvanishing premise.
- Normalized Gaussian densities: `hμ` and `hD` are scoped only to the normalized clause, where
 they are required for the quotients.
- Determinant retention: the normalized density identity retains the exact determinant ratio;
 the following equality gives its diagonal product form `∏ D_i/μ_i`.
- Cutoff-zero modes: excluded from the retained carrier; the imported helper
 `movingSlowZeroCutoff_dispersion_eq` gives `D_i=μ_i` there. This helper result is not included
 in the statement above.
- Remaining graph-node clause: the dominated moving first-step bulk-window limit is not included
 in this algebra helper and remains blocked with `#moving-cutoff-first-step`.
- Source: the proof of Lemma 5.27 [`lem:moving-first-integration`]; the reused finite-mode algebra is the 
 `MovingFirstIntegrationGaussian.lean`.
-/

/-!
## Helper statement — physical finite-mode Gaussian algebra

Verbatim Lean statement:

```lean
theorem movingFirstIntegrationGaussianReorganization_physicalAlgebraHelper {n : ℕ}
    (source : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter source.toSmall.s₀.1 source.toSmall.bStar)
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ)
    (hchart : ∀ i, q i ∈ physicalDispersionLocalChart (sourceFastSetup source y) (ω i))
    (hpositive : ∀ i, 0 < movingSlowPhysicalModeCutoff (sourceFastSetup source y) (q i))
    (interaction : Algebra n) :
    let P := sourceFastSetup source y
    berezin n (interaction * bilinearExp n
        (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) =
      berezin n ((interaction * bilinearExp n
          (movingSlowJetKernel (fun i => movingSlowPhysicalModeJet P (ω i) (q i)))) *
        bilinearExp n
          (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) ∧
    (∀ (hμ : Matrix.det (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) ≠ 0)
        (hD : Matrix.det (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) ≠ 0),
      movingSlowGaussianDensity (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) interaction =
        (Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) /
          Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) *
          movingSlowGaussianDensity (movingSlowQuadraticKernel
              (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
              (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))
            (interaction * bilinearExp n
              (movingSlowJetKernel (fun i => movingSlowPhysicalModeJet P (ω i) (q i)))) ∧
        Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) /
          Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) =
          ∏ i, movingSlowPhysicalModeDressedSymbol P (ω i) (q i) /
            movingSlowPhysicalModeBareSymbol P (ω i) (q i)) ∧
    (∀ i, physicalDispersionCutoff P
        (movingSlowPhysicalModeMomentum P (ω i) (q i)) =
          movingSlowPhysicalModeCutoff P (q i) ∧
      movingSlowPhysicalModeBareSymbol P (ω i) (q i) /
          (movingSlowPhysicalModeCutoff P (q i) : ℂ) =
        movingSlowPhysicalModeDressedSymbol P (ω i) (q i) /
              (movingSlowPhysicalModeCutoff P (q i) : ℂ) +
          movingSlowPhysicalModeJet P (ω i) (q i)) ∧
    (∀ k, physicalDispersionCutoff P k = 0 →
      physicalDressedDispersion P k = P.mu k)
```

* Physical covariance data: `source` and `y` select the source-generated physical setup `P`,
  which supplies the actual bare symbol `μ`, moving cutoff `X_y`, dressed symbol `D_y`, and chart
  jet `J_{y,ω}`.
* Finite Fourier grid and slow field insertion: `n`, the mode maps `ω` and `q`, and
  `interaction : Algebra n` give the retained modes and arbitrary interaction insertion.
* Chart quantifier: `hchart` states that each mode is on its selected `ω` chart; the final
  conjunct identifies the full moving cutoff with the chart cutoff at each selected momentum.
* Retained-mode restriction: `hpositive` says the adapted cutoff is positive at every retained
  mode; zero-cutoff modes are not included in this finite carrier.
* Exact inverse-covariance identity: the last equality is `μ/χ_y = D_y/χ_y + J_{y,ω}`.
* Unnormalized Gaussian identity and singular-mode coverage: the first conjunct is unconditional
  in the determinants and inserts the actual compensating jet.
* Normalized densities and retained determinant: `hμ` and `hD` are scoped only to the density
  clause; it retains the exact determinant quotient, then rewrites it as `∏ D_y/μ`.
* Zero-cutoff modes: the last conjunct proves `X_y=0 → D_y=μ`. Its proof uses the source cutoff's
  nonnegativity, derived from its radial monotonicity and outer zero condition.
* Source algebra covered: the proof of Lemma 5.27 [`lem:moving-first-integration`].
* The graph node additionally concludes the dominated first-step bulk-window limit in the proof of Lemma 5.27 [`lem:moving-first-integration`].
-/

/-!
## Statement — `physicalCompensatingTerm_node`

Lean statement, verbatim:

```lean
theorem physicalCompensatingTerm_node {n : ℕ}
    (source : DressedDispersionSourceFastFamily)
    (y : DressedSourceParameter source.toSmall.s₀.1 source.toSmall.bStar)
    (ω : Fin n → Fin 2) (q : Fin n → ℝ × ℝ)
    (hchart : ∀ i, q i ∈ physicalDispersionLocalChart (sourceFastSetup source y) (ω i))
    (hpositive : ∀ i, 0 < movingSlowPhysicalModeCutoff (sourceFastSetup source y) (q i)) :
    let P := sourceFastSetup source y
    movingSlowQuadraticKernel
        (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
        (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)) =
      movingSlowJetKernel (fun i => movingSlowPhysicalModeJet P (ω i) (q i)) +
        movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)) ∧
    ∀ interaction : Algebra n,
    berezin n (interaction * bilinearExp n
        (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) =
      berezin n ((interaction * bilinearExp n
          (movingSlowJetKernel (fun i => movingSlowPhysicalModeJet P (ω i) (q i)))) *
        bilinearExp n
          (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) ∧
    (∀ (hμ : Matrix.det (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) ≠ 0)
        (hD : Matrix.det (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) ≠ 0),
      movingSlowGaussianDensity (movingSlowQuadraticKernel
          (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
          (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) interaction =
        (Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) /
          Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))) *
          movingSlowGaussianDensity (movingSlowQuadraticKernel
              (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
              (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ)))
            (interaction * bilinearExp n
              (movingSlowJetKernel (fun i => movingSlowPhysicalModeJet P (ω i) (q i)))) ∧
        Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeDressedSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) /
          Matrix.det (movingSlowQuadraticKernel
            (fun i => movingSlowPhysicalModeBareSymbol P (ω i) (q i))
            (fun i => (movingSlowPhysicalModeCutoff P (q i) : ℂ))) =
          ∏ i, movingSlowPhysicalModeDressedSymbol P (ω i) (q i) /
            movingSlowPhysicalModeBareSymbol P (ω i) (q i))
```

* The moving parameter `y` and paired chart `ω` are carried by the physical source family and
  the mode map; `q i` is restricted to its selected local chart by `hchart`.
* `hpositive` restricts the finite Fourier carrier to retained slow modes, where the source
  quadratic forms divide by the slow cutoff.
* The left side is the inverse covariance kernel for `X_y/μ`; the final term is the inverse
  covariance kernel for `X_y/D_y`.
* The middle kernel is exactly the compensating `J_{y,ω}` quadratic interaction. In the finite
  Fourier representation it is the source term
  `Σ_{ω,x} ψ_{b,ω}(x) J_{y,ω}(-i∇) ψ_{w,ω}(x)` (eq. (5.24) [`eq:physical-compensating-term`]).
* The identity is proved from `physicalDressedDispersion_chartFactorization`, hence from
  `μ-D_y=χ_yJ_{y,ω}` on each chart. No determinant nonvanishing condition is needed for this
  interaction identity; the separate normalized-density clause scopes such conditions to the
  quotients.
* Source quantifiers: `ω∈{+,-}` and the finite retained modes `i`; the modewise statement
  reconstructs the displayed translation-invariant lattice quadratic form by Fourier inversion.
* For every interaction insertion, the second conjunct is the exact Berezin identity
  inserting `bilinearExp n (movingSlowJetKernel ...)` into the interaction.
* The normalized clause retains the determinant quotient and its mode product.
  Its nonvanishing binders occur only at these quotients. Both clauses are
  projections of `movingFirstIntegrationGaussianReorganization_physicalAlgebraHelper`.
* Source: eq. (5.24) [`eq:physical-compensating-term`]; the proof of Lemma 5.27 [`lem:moving-first-integration`].

-/
