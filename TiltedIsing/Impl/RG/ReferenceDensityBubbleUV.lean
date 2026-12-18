-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityBubbleLimit
public import TiltedIsing.Impl.RG.ReferenceDensityShells
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Order.UpperLower
import Mathlib.Tactic

/-!
# The Riemann integrand for the torus bubble ultraviolet limit

This module turns the exact rescaled Ward difference into a half-shifted lattice sum. The
regularized inverse dispersion agrees with the true inverse on the cutoff transition annulus and
stays bounded at zero, where the centered cutoff difference vanishes for all sufficiently fine
meshes.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Bornology MeasureTheory Filter
open scoped BigOperators Pointwise Topology

/-- The physical scaled momentum associated with a dimensionless Riemann coordinate. -/
noncomputable def referenceDensityBubbleUVCoordinate (L : ℝ) (z : Fin 2 → ℝ) : ℝ × ℝ :=
  (2 * Real.pi / L) • (z 0, z 1)

/-- A regularized inverse Dirac multiplier, equal to the inverse off the unit disk. -/
noncomputable def referenceDensityBubbleRegularizedInverse (ω : Bool) (q : ℝ × ℝ) : ℂ :=
  star (referenceDensityDiracDispersion ω ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) /
    ((max ((momentumNorm q) ^ 2) (1 / 4 : ℝ) : ℝ) : ℂ)

/-- The complex Dirac symbol has Euclidean norm equal to the momentum radius. -/
theorem referenceDensityDiracDispersion_norm (ω : Bool) (q : ℝ × ℝ) :
    ‖referenceDensityDiracDispersion ω ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))‖ =
      momentumNorm q := by
  cases ω <;>
    simp [referenceDensityDiracDispersion, momentumNorm, Complex.norm_def,
      Complex.normSq] <;> ring_nf

private theorem referenceDensityDiracDispersion_add (z w : ℂ) :
    referenceDensityDiracDispersion false (z + w) =
      referenceDensityDiracDispersion false z +
        referenceDensityDiracDispersion false w := by
  simp [referenceDensityDiracDispersion]
  ring

/-- The Euclidean momentum radius is subadditive. -/
theorem referenceDensityMomentumNorm_add_le (q r : ℝ × ℝ) :
    momentumNorm (q + r) ≤ momentumNorm q + momentumNorm r := by
  rw [← referenceDensityDiracDispersion_norm false (q + r),
    ← referenceDensityDiracDispersion_norm false q,
    ← referenceDensityDiracDispersion_norm false r]
  have hcoord : (((q + r).1 : ℂ) + Complex.I * ((q + r).2 : ℂ)) =
      (((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) +
        ((r.1 : ℂ) + Complex.I * (r.2 : ℂ))) := by
    apply Complex.ext <;> simp
  rw [hcoord, referenceDensityDiracDispersion_add]
  exact norm_add_le _ _

private theorem referenceDensityMomentumNorm_smul_nonneg (q : ℝ × ℝ) (a : ℝ)
    (ha : 0 < a) :
    momentumNorm (a • q) = a * momentumNorm q := by
  change momentumNorm (a * q.1, a * q.2) = _
  exact momentumNorm_scale q a ha

/-- The regularized inverse is uniformly bounded by two. -/
theorem referenceDensityBubbleRegularizedInverse_norm_le (ω : Bool) (q : ℝ × ℝ) :
    ‖referenceDensityBubbleRegularizedInverse ω q‖ ≤ 2 := by
  rw [referenceDensityBubbleRegularizedInverse, norm_div, norm_star,
    Complex.norm_real, referenceDensityDiracDispersion_norm]
  have hr : 0 ≤ momentumNorm q := momentumNorm_nonneg q
  have hden : 0 < max ((momentumNorm q) ^ 2) (1 / 4 : ℝ) := by positivity
  rw [Real.norm_eq_abs, abs_of_pos hden]
  by_cases h : momentumNorm q ≤ 1 / 2
  · rw [max_eq_right (by nlinarith : momentumNorm q ^ 2 ≤ (1 / 4 : ℝ))]
    nlinarith [hr]
  · rw [max_eq_left (by nlinarith : (1 / 4 : ℝ) ≤ momentumNorm q ^ 2)]
    have hp : 0 < momentumNorm q := by linarith
    rw [div_le_iff₀ (sq_pos_of_pos hp)]
    nlinarith [hr, not_le.mp h]

/-- On the transition annulus the regularized inverse is the genuine inverse dispersion. -/
theorem referenceDensityBubbleRegularizedInverse_eq_inv (ω : Bool) (q : ℝ × ℝ)
    (hq : 1 / 2 ≤ momentumNorm q) :
    referenceDensityBubbleRegularizedInverse ω q =
      (referenceDensityDiracDispersion ω ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))⁻¹ := by
  have hqpos : 0 < momentumNorm q := by linarith
  have hq2 : (1 / 4 : ℝ) ≤ momentumNorm q ^ 2 := by nlinarith
  rw [referenceDensityBubbleRegularizedInverse,
    max_eq_left hq2]
  have hD : referenceDensityDiracDispersion ω
      ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ≠ 0 := by
    intro hz
    have hn := referenceDensityDiracDispersion_norm ω q
    rw [hz, norm_zero] at hn
    linarith
  let D := referenceDensityDiracDispersion ω
    ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))
  have hmul :
      D * star D =
        ((momentumNorm q ^ 2 : ℝ) : ℂ) := by
    calc
      D * star D = star D * D := mul_comm _ _
      _ = (Complex.normSq D : ℂ) := by
        rw [Complex.normSq_eq_conj_mul_self]
        simp [D, Complex.star_def, mul_comm]
      _ = (‖D‖ ^ 2 : ℝ) := by rw [Complex.normSq_eq_norm_sq]
      _ = ((momentumNorm q) ^ 2 : ℝ) := by
        rw [referenceDensityDiracDispersion_norm]
  change
    star D /
        ((momentumNorm q ^ 2 : ℝ) : ℂ) = _
  have hnormsq : ((momentumNorm q ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 2 hqpos.ne')
  field_simp [hD, hnormsq]
  rw [mul_comm (star D) D, hmul]

/-- Centered cutoff difference quotient in the physical scaled momentum. -/
noncomputable def referenceDensityBubbleUVDifference (L : ℝ) (n : ℕ)
    (p : ℤ × ℤ) (q : ℝ × ℝ) : ℝ :=
  referenceDensityHoneycombCutoffDifferenceQuotient
    (referenceDensityPeriodicMomentum L p) n q

/-- A centered profile difference vanishes in the inner disk when the two shifted points stay
inside the unit disk. -/
theorem referenceDensityBubbleUVDifference_zero_of_small_momentum
    (L : ℝ) (n : ℕ) (p : ℤ × ℤ) (q : ℝ × ℝ)
    (hsmall : (((n + 1 : ℕ) : ℝ)⁻¹) *
      momentumNorm (referenceDensityPeriodicMomentum L p) ≤ 1 / 2)
    (hq : momentumNorm q ≤ 1 / 2) :
    referenceDensityBubbleUVDifference L n p q = 0 := by
  have hδ : 0 < (((n + 1 : ℕ) : ℝ)⁻¹) := by positivity
  have hshift := referenceDensityMomentumNorm_smul_nonneg
    (referenceDensityPeriodicMomentum L p) (((n + 1 : ℕ) : ℝ)⁻¹) hδ
  have hplus : momentumNorm
      (q + (((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) ≤ 1 := by
    calc
      _ ≤ momentumNorm q + momentumNorm
          ((((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) :=
        referenceDensityMomentumNorm_add_le _ _
      _ = momentumNorm q + (((n + 1 : ℕ) : ℝ)⁻¹) *
          momentumNorm (referenceDensityPeriodicMomentum L p) := by rw [hshift]
      _ ≤ 1 := by linarith
  have hnegativeNorm : momentumNorm
      (-((((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p)) =
        (((n + 1 : ℕ) : ℝ)⁻¹) *
          momentumNorm (referenceDensityPeriodicMomentum L p) := by
    rw [show -((((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) =
      (((n + 1 : ℕ) : ℝ)⁻¹) • -referenceDensityPeriodicMomentum L p by simp]
    have hnegEq : momentumNorm (-referenceDensityPeriodicMomentum L p) =
        momentumNorm (referenceDensityPeriodicMomentum L p) := by
      simp [momentumNorm]
    rw [referenceDensityMomentumNorm_smul_nonneg _ _ hδ, hnegEq]
  have hminus : momentumNorm
      (q - (((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) ≤ 1 := by
    calc
      _ = momentumNorm
          (q + -((((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p)) := by
        congr 1
      _ ≤ momentumNorm q + momentumNorm
          (-((((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p)) :=
        referenceDensityMomentumNorm_add_le _ _
      _ ≤ 1 := by rw [hnegativeNorm]; linarith
  have hcutPlus := honeycombShellCutoff_one _ hplus
  have hcutMinus := honeycombShellCutoff_one _ hminus
  have hcutPlus' : honeycombShellCutoff
      (q + (((n : ℝ) + 1)⁻¹) • referenceDensityPeriodicMomentum L p) = 1 := by
    convert hcutPlus using 1 <;> congr 1 <;> simp
  have hcutMinus' : honeycombShellCutoff
      (q - (((n : ℝ) + 1)⁻¹) • referenceDensityPeriodicMomentum L p) = 1 := by
    convert hcutMinus using 1 <;> congr 1 <;> simp
  simp [referenceDensityBubbleUVDifference,
    referenceDensityHoneycombCutoffDifferenceQuotient, hcutPlus', hcutMinus']

/-- On every sampled mode, multiplying the regularized difference-quotient term by the Riemann
mesh gives the Ward numerator divided by the scaled Dirac symbol. The inner disk contributes
zero on both sides; on the transition annulus the regularized multiplier is the genuine inverse. -/
theorem referenceDensityBubbleUVQuotientTerm_eq_scaledWardTerm
    (L : ℝ) (n : ℕ) (ω : Bool) (p : ℤ × ℤ) (q : ℝ × ℝ)
    (hsmall : (((n + 1 : ℕ) : ℝ)⁻¹) *
      momentumNorm (referenceDensityPeriodicMomentum L p) ≤ 1 / 2) :
    ((((n + 1 : ℕ) : ℝ)⁻¹ : ℂ) *
        (honeycombShellCutoff q : ℂ) *
        (referenceDensityBubbleUVDifference L n p q : ℂ) *
        referenceDensityBubbleRegularizedInverse ω q) =
      (honeycombShellCutoff q : ℂ) *
        ((honeycombShellCutoff
          (q + (((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) : ℂ) -
         (honeycombShellCutoff
          (q - (((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) : ℂ)) /
        referenceDensityDiracDispersion ω ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) := by
  let δ : ℝ := (((n + 1 : ℕ) : ℝ)⁻¹)
  let v : ℝ × ℝ := referenceDensityPeriodicMomentum L p
  let D : ℂ := referenceDensityDiracDispersion ω ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))
  have hδ : δ ≠ 0 := by
    dsimp [δ]
    positivity
  have hraw :
      (((honeycombShellCutoff (q + δ • v) - honeycombShellCutoff (q - δ • v) : ℝ) : ℂ)) =
        (δ : ℂ) * (referenceDensityBubbleUVDifference L n p q : ℂ) := by
    rw [referenceDensityBubbleUVDifference,
      referenceDensityHoneycombCutoffDifferenceQuotient]
    dsimp [δ, v]
    push_cast
    field_simp [hδ]
  have hrawC :
      (honeycombShellCutoff
          (q + (((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) : ℂ) -
        (honeycombShellCutoff
          (q - (((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) : ℂ) =
        (((n + 1 : ℕ) : ℂ)⁻¹) *
          (referenceDensityBubbleUVDifference L n p q : ℂ) := by
    simpa [δ, v] using hraw
  have hmeshR : (((n + 1 : ℕ) : ℝ)⁻¹) = ((n : ℝ) + 1)⁻¹ := by
    norm_num
  by_cases hq : momentumNorm q ≤ 1 / 2
  · have hquot := referenceDensityBubbleUVDifference_zero_of_small_momentum
      L n p q (by simpa [δ, v] using hsmall) hq
    have hnumC :
        (honeycombShellCutoff
            (q + (((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) : ℂ) -
          (honeycombShellCutoff
            (q - (((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) : ℂ) = 0 := by
      rw [hrawC, hquot]
      simp
    rw [hmeshR] at hnumC
    simp [hquot, hnumC]
  · have hq' : 1 / 2 ≤ momentumNorm q := le_of_not_ge hq
    have hinv := referenceDensityBubbleRegularizedInverse_eq_inv ω q hq'
    have hD : referenceDensityDiracDispersion ω
        ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) ≠ 0 := by
      intro hz
      have hn := referenceDensityDiracDispersion_norm ω q
      rw [hz, norm_zero] at hn
      linarith
    rw [hinv]
    calc
      (((n + 1 : ℕ) : ℂ)⁻¹) * (honeycombShellCutoff q : ℂ) *
          (referenceDensityBubbleUVDifference L n p q : ℂ) *
          (referenceDensityDiracDispersion ω ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))⁻¹ =
        (honeycombShellCutoff q : ℂ) *
          ((((n + 1 : ℕ) : ℂ)⁻¹) *
            (referenceDensityBubbleUVDifference L n p q : ℂ) *
            (referenceDensityDiracDispersion ω ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))⁻¹) := by
          ring
      _ = (honeycombShellCutoff q : ℂ) *
          (((honeycombShellCutoff
            (q + (((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) : ℂ) -
            (honeycombShellCutoff
            (q - (((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) : ℂ)) *
            (referenceDensityDiracDispersion ω
              ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)))⁻¹) := by
          rw [← hrawC]
      _ = (honeycombShellCutoff q : ℂ) *
          ((honeycombShellCutoff
            (q + (((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) : ℂ) -
            (honeycombShellCutoff
            (q - (((n + 1 : ℕ) : ℝ)⁻¹) • referenceDensityPeriodicMomentum L p) : ℂ)) /
            referenceDensityDiracDispersion ω
              ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) := by
          rw [div_eq_mul_inv]
          ring

/-- The varying complex integrand on the dimensionless Riemann plane. -/
noncomputable def referenceDensityBubbleUVIntegrandSeq (L : ℝ) (ω : Bool)
    (p : ℤ × ℤ) (n : ℕ) (z : Fin 2 → ℝ) : ℂ :=
  let q := referenceDensityBubbleUVCoordinate L z
  (honeycombShellCutoff q : ℂ) *
    (referenceDensityBubbleUVDifference L n p q : ℂ) *
      referenceDensityBubbleRegularizedInverse ω q

/-- The limiting transition-annulus integrand. -/
noncomputable def referenceDensityBubbleUVIntegrand (L : ℝ) (ω : Bool)
    (p : ℤ × ℤ) (z : Fin 2 → ℝ) : ℂ :=
  let q := referenceDensityBubbleUVCoordinate L z
  (honeycombShellCutoff q : ℂ) *
    (2 * (fderiv ℝ honeycombShellCutoff q) (referenceDensityPeriodicMomentum L p) : ℂ) *
      referenceDensityBubbleRegularizedInverse ω q

/-- The varying integrands converge uniformly on the full dimensionless plane. -/
theorem referenceDensityBubbleUVIntegrandSeq_eventually_uniform (L : ℝ) (ω : Bool)
    (p : ℤ × ℤ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ z : Fin 2 → ℝ,
      ‖referenceDensityBubbleUVIntegrandSeq L ω p n z -
        referenceDensityBubbleUVIntegrand L ω p z‖ < ε := by
  intro ε hε
  have hquot := referenceDensityHoneycombCutoffDifferenceQuotient_eventually_uniform
    (referenceDensityPeriodicMomentum L p) (ε / 2) (by linarith)
  filter_upwards [hquot] with n hn z
  let q := referenceDensityBubbleUVCoordinate L z
  have hcut : 0 ≤ honeycombShellCutoff q ∧ honeycombShellCutoff q ≤ 1 := by
    constructor
    · exact Real.smoothTransition.nonneg _
    · exact Real.smoothTransition.le_one _
  have hreg := referenceDensityBubbleRegularizedInverse_norm_le ω q
  have hdiff := hn q
  have hnorm :
      ‖(honeycombShellCutoff q : ℂ) *
          ((referenceDensityBubbleUVDifference L n p q : ℂ) -
            (2 * (fderiv ℝ honeycombShellCutoff q)
              (referenceDensityPeriodicMomentum L p) : ℂ)) *
          referenceDensityBubbleRegularizedInverse ω q‖ < ε := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hcut.1]
    have hq' : ‖(referenceDensityBubbleUVDifference L n p q : ℂ) -
              (2 * (fderiv ℝ honeycombShellCutoff q)
                (referenceDensityPeriodicMomentum L p) : ℂ)‖ < ε / 2 := by
      norm_cast
    have hfirst : honeycombShellCutoff q *
              ‖(referenceDensityBubbleUVDifference L n p q : ℂ) -
                (2 * (fderiv ℝ honeycombShellCutoff q)
                  (referenceDensityPeriodicMomentum L p) : ℂ)‖ < ε / 2 := by
      calc
        _ ≤ 1 * ‖(referenceDensityBubbleUVDifference L n p q : ℂ) -
              (2 * (fderiv ℝ honeycombShellCutoff q)
                (referenceDensityPeriodicMomentum L p) : ℂ)‖ :=
          mul_le_mul_of_nonneg_right hcut.2 (norm_nonneg _)
        _ < ε / 2 := by simpa using hq'
    have hfirstNonneg : 0 ≤ honeycombShellCutoff q *
              ‖(referenceDensityBubbleUVDifference L n p q : ℂ) -
                (2 * (fderiv ℝ honeycombShellCutoff q)
                  (referenceDensityPeriodicMomentum L p) : ℂ)‖ :=
      mul_nonneg hcut.1 (norm_nonneg _)
    calc
      honeycombShellCutoff q *
          ‖(referenceDensityBubbleUVDifference L n p q : ℂ) -
            (2 * (fderiv ℝ honeycombShellCutoff q)
              (referenceDensityPeriodicMomentum L p) : ℂ)‖ *
            ‖referenceDensityBubbleRegularizedInverse ω q‖
        ≤ (honeycombShellCutoff q *
            ‖(referenceDensityBubbleUVDifference L n p q : ℂ) -
              (2 * (fderiv ℝ honeycombShellCutoff q)
                (referenceDensityPeriodicMomentum L p) : ℂ)‖) * 2 :=
              mul_le_mul_of_nonneg_left hreg hfirstNonneg
      _ < ε := by nlinarith [hfirst, hε]
  have heq :
      referenceDensityBubbleUVIntegrandSeq L ω p n z -
          referenceDensityBubbleUVIntegrand L ω p z =
        (honeycombShellCutoff q : ℂ) *
          ((referenceDensityBubbleUVDifference L n p q : ℂ) -
            (2 * (fderiv ℝ honeycombShellCutoff q)
              (referenceDensityPeriodicMomentum L p) : ℂ)) *
          referenceDensityBubbleRegularizedInverse ω q := by
    simp [referenceDensityBubbleUVIntegrandSeq, referenceDensityBubbleUVIntegrand,
      referenceDensityBubbleUVDifference, q]
    ring
  rw [heq]
  exact hnorm

/-- The dimensionless square contains the support of every Riemann integrand because the radial
cutoff vanishes outside the radius-two disk and `2π/L` converts that disk to radius `L/π`. -/
noncomputable def referenceDensityBubbleUVBox (L : ℝ) : Set (Fin 2 → ℝ) :=
  Set.Icc (fun _ : Fin 2 => -(L + 1)) (fun _ : Fin 2 => L + 1)

/-- The box is bounded and Jordan measurable, as needed by the half-shifted lattice theorem. -/
theorem referenceDensityBubbleUVBox_basic (L : ℝ) (hL : 0 < L) :
    IsBounded (referenceDensityBubbleUVBox L) ∧
      MeasurableSet (referenceDensityBubbleUVBox L) ∧
      volume (frontier (referenceDensityBubbleUVBox L)) = 0 := by
  refine ⟨Metric.isBounded_Icc _ _, measurableSet_Icc, ?_⟩
  exact Set.ordConnected_Icc.null_frontier

private theorem referenceDensityBubbleUVBox_scaledRegion_finite (L : ℝ) (hL : 0 < L)
    (N : ℕ) :
    (referenceDensityBubbleUVBox L ∩
      (((2 ^ N : ℕ) : ℝ)⁻¹ •
        (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))).Finite := by
  classical
  let c : ℝ := ((2 ^ N : ℕ) : ℝ)
  have hc : c ≠ 0 := by
    dsimp [c]
    positivity
  let S : Set (Fin 2 → ℝ) :=
    referenceDensityBubbleUVBox L ∩
      (((2 ^ N : ℕ) : ℝ)⁻¹ •
        (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))
  have hright : (c • referenceDensityBubbleUVBox L ∩
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))).Finite :=
    ZSpan.setFinite_inter _
      (IsBounded.smul₀ (referenceDensityBubbleUVBox_basic L hL).1 c)
  let e : ↑S ≃ ↑(c • referenceDensityBubbleUVBox L ∩
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))) :=
    Equiv.subtypeEquiv (Equiv.smulRight hc) (fun x => by
      dsimp [S, Equiv.smulRight_apply]
      rw [Set.mem_inter_iff, Set.mem_inter_iff]
      constructor
      · rintro ⟨hxS, hxL⟩
        exact ⟨(Set.smul_mem_smul_set_iff₀ hc (referenceDensityBubbleUVBox L) x).mpr hxS,
          (Set.mem_inv_smul_set_iff₀ hc
            (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)) x).mp hxL⟩
      · rintro ⟨hxS, hxL⟩
        exact ⟨(Set.smul_mem_smul_set_iff₀ hc (referenceDensityBubbleUVBox L) x).mp hxS,
          (Set.mem_inv_smul_set_iff₀ hc
            (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)) x).mpr hxL⟩)
  letI : Finite ↑(c • referenceDensityBubbleUVBox L ∩
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))) := hright.to_subtype
  exact Finite.of_equiv _ e.symm

/-- The limiting integrand is continuous. -/
theorem referenceDensityBubbleUVIntegrand_continuous (L : ℝ) (hL : L ≠ 0)
    (ω : Bool) (p : ℤ × ℤ) :
    Continuous (referenceDensityBubbleUVIntegrand L ω p) := by
  have hq : Continuous (referenceDensityBubbleUVCoordinate L) := by
    change Continuous fun z : Fin 2 → ℝ => (2 * Real.pi / L) • (z 0, z 1)
    fun_prop
  have hχ : Continuous fun z : Fin 2 → ℝ =>
      (honeycombShellCutoff (referenceDensityBubbleUVCoordinate L z) : ℂ) := by
    exact Complex.continuous_ofReal.comp
      (honeycombShellCutoff_contDiff.continuous.comp hq)
  have hderiv : Continuous fun z : Fin 2 → ℝ =>
      ((fderiv ℝ honeycombShellCutoff (referenceDensityBubbleUVCoordinate L z))
        (referenceDensityPeriodicMomentum L p) : ℂ) := by
    have hpair : Continuous fun z : Fin 2 → ℝ =>
        (referenceDensityBubbleUVCoordinate L z, referenceDensityPeriodicMomentum L p) :=
      hq.prodMk continuous_const
    exact Complex.continuous_ofReal.comp
      ((honeycombShellCutoff_contDiff.continuous_fderiv_apply (by norm_num)).comp hpair)
  have hreg : Continuous fun z : Fin 2 → ℝ =>
      referenceDensityBubbleRegularizedInverse ω (referenceDensityBubbleUVCoordinate L z) := by
    have hnum : Continuous fun z : Fin 2 → ℝ =>
        star (referenceDensityDiracDispersion ω
          (((referenceDensityBubbleUVCoordinate L z).1 : ℂ) +
            Complex.I * ((referenceDensityBubbleUVCoordinate L z).2 : ℂ))) := by
      have hdisp : Continuous fun z : Fin 2 → ℝ =>
          referenceDensityDiracDispersion ω
            (((referenceDensityBubbleUVCoordinate L z).1 : ℂ) +
              Complex.I * ((referenceDensityBubbleUVCoordinate L z).2 : ℂ)) := by
        cases ω <;> simp [referenceDensityDiracDispersion] <;> fun_prop
      exact Complex.continuous_conj.comp hdisp
    have hden : Continuous fun z : Fin 2 → ℝ =>
        ((max (momentumNorm (referenceDensityBubbleUVCoordinate L z) ^ 2)
          (1 / 4 : ℝ) : ℝ) : ℂ) := by
      have hrad : Continuous fun z : Fin 2 → ℝ =>
          momentumNorm (referenceDensityBubbleUVCoordinate L z) := by
        fun_prop [momentumNorm]
      exact Complex.continuous_ofReal.comp
        (continuous_max.comp ((hrad.pow 2).prodMk continuous_const))
    have hden0 (z : Fin 2 → ℝ) :
        ((max (momentumNorm (referenceDensityBubbleUVCoordinate L z) ^ 2)
          (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    exact hnum.div hden hden0
  exact hχ.mul (by norm_num; exact hderiv.const_mul 2) |>.mul hreg

private theorem referenceDensityAbsCoord_le_momentumNorm (q : ℝ × ℝ) :
    |q.1| ≤ momentumNorm q ∧ |q.2| ≤ momentumNorm q := by
  constructor
  · rw [← Real.sqrt_sq_eq_abs q.1]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg q.2]
  · rw [← Real.sqrt_sq_eq_abs q.2]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg q.1]

/-- The cutoff vanishes outside the fixed dimensionless box used for the UV Riemann integral. -/
theorem referenceDensityBubbleUVCoordinate_cutoff_zero_of_not_mem_box
    (L : ℝ) (hL : 0 < L) (z : Fin 2 → ℝ)
    (hz : z ∉ referenceDensityBubbleUVBox L) :
    honeycombShellCutoff (referenceDensityBubbleUVCoordinate L z) = 0 := by
  have hz' : ¬ ∀ i : Fin 2, -(L + 1) ≤ z i ∧ z i ≤ L + 1 := by
    intro hall
    apply hz
    change (fun _ : Fin 2 => -(L + 1)) ≤ z ∧ z ≤ (fun _ : Fin 2 => L + 1)
    constructor
    · intro i
      exact (hall i).1
    · intro i
      exact (hall i).2
  push_neg at hz'
  obtain ⟨i, hi⟩ := hz'
  have hzi : L < |z i| := by
    by_cases hlo : -(L + 1) ≤ z i
    · have hhi : L + 1 < z i := hi hlo
      rw [abs_of_pos (by linarith : 0 < z i)]
      linarith
    · have hneg' : z i < -(L + 1) := lt_of_not_ge hlo
      rw [abs_of_neg (by linarith : z i < 0)]
      linarith
  let c : ℝ := 2 * Real.pi / L
  have hc : 0 < c := by dsimp [c]; exact div_pos (by positivity) hL
  have hcL : c * L = 2 * Real.pi := by
    dsimp [c]
    field_simp [ne_of_gt hL]
  have hscaled : 2 * Real.pi < c * |z i| := by
    rw [← hcL]
    exact mul_lt_mul_of_pos_left hzi hc
  have hradCoord : 2 < c * |z i| := by
    have hpi : 2 < 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    exact hpi.trans hscaled
  let q := referenceDensityBubbleUVCoordinate L z
  have hq1 : q.1 = c * z 0 := by
    simp [q, referenceDensityBubbleUVCoordinate, c, Prod.smul_mk]
  have hq2 : q.2 = c * z 1 := by
    simp [q, referenceDensityBubbleUVCoordinate, c, Prod.smul_mk]
  have hcoord : |q.1| = c * |z i| ∨ |q.2| = c * |z i| := by
    fin_cases i
    · left
      rw [hq1, abs_mul, abs_of_pos hc]
      simp
    · right
      rw [hq2, abs_mul, abs_of_pos hc]
      simp
  have hrad : 2 < momentumNorm q := by
    rcases hcoord with hcoord | hcoord
    · exact lt_of_lt_of_le (hcoord ▸ hradCoord)
        (referenceDensityAbsCoord_le_momentumNorm q).1
    · exact lt_of_lt_of_le (hcoord ▸ hradCoord)
        (referenceDensityAbsCoord_le_momentumNorm q).2
  exact honeycombShellCutoff_zero q (le_of_lt hrad)

/-- The limiting bubble integrand vanishes outside its declared integration box. -/
theorem referenceDensityBubbleUVIntegrand_eq_zero_of_not_mem_box
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) (z : Fin 2 → ℝ)
    (hz : z ∉ referenceDensityBubbleUVBox L) :
    referenceDensityBubbleUVIntegrand L ω p z = 0 := by
  have hχ := referenceDensityBubbleUVCoordinate_cutoff_zero_of_not_mem_box L hL z hz
  simp [referenceDensityBubbleUVIntegrand, hχ]

/-- The limiting integrand is compactly supported inside the fixed dimensionless square. -/
theorem referenceDensityBubbleUVIntegrand_hasCompactSupport (L : ℝ) (hL : 0 < L)
    (ω : Bool) (p : ℤ × ℤ) :
    HasCompactSupport (referenceDensityBubbleUVIntegrand L ω p) := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  apply Function.support_subset_iff'.mpr
  intro z hz
  have hχ := referenceDensityBubbleUVCoordinate_cutoff_zero_of_not_mem_box L hL z hz
  simp [referenceDensityBubbleUVIntegrand, hχ]

/-- Compact support upgrades continuity of the limiting integrand to uniform continuity. -/
theorem referenceDensityBubbleUVIntegrand_uniformContinuous (L : ℝ) (hL : 0 < L)
    (ω : Bool) (p : ℤ × ℤ) :
    UniformContinuous (referenceDensityBubbleUVIntegrand L ω p) := by
  have hcont := referenceDensityBubbleUVIntegrand_continuous L (ne_of_gt hL) ω p
  exact hcont.uniformContinuous_of_tendsto_cocompact
    (referenceDensityBubbleUVIntegrand_hasCompactSupport L hL ω p).is_zero_at_infty

/-- The limiting integrand is integrable on the dimensionless Riemann square. -/
theorem referenceDensityBubbleUVIntegrand_integrableOn (L : ℝ) (hL : 0 < L)
    (ω : Bool) (p : ℤ × ℤ) :
    IntegrableOn (referenceDensityBubbleUVIntegrand L ω p)
      (referenceDensityBubbleUVBox L) := by
  have hcont := referenceDensityBubbleUVIntegrand_continuous L (ne_of_gt hL) ω p
  exact hcont.continuousOn.integrableOn_compact isCompact_Icc

/-- The varying Riemann sums of the cutoff difference quotient converge to the transition-annulus
integral. -/
theorem referenceDensityBubbleUVRiemannSum_tendsto_integral (L : ℝ) (hL : 0 < L)
    (ω : Bool) (p : ℤ × ℤ) :
    Tendsto
      (referenceDensityHalfShiftedComplexRiemannSumSeq (referenceDensityBubbleUVBox L)
        (referenceDensityBubbleUVIntegrandSeq L ω p))
      atTop
      (𝓝 (∫ z in referenceDensityBubbleUVBox L,
        referenceDensityBubbleUVIntegrand L ω p z)) := by
  rcases referenceDensityBubbleUVBox_basic L hL with ⟨hB, hM, hF⟩
  exact referenceDensityHalfShiftedComplexRiemannSumSeq_tendsto_integral
    (referenceDensityBubbleUVBox L)
    (referenceDensityBubbleUVIntegrandSeq L ω p)
    (referenceDensityBubbleUVIntegrand L ω p)
    (referenceDensityBubbleUVIntegrand_continuous L (ne_of_gt hL) ω p)
    (referenceDensityBubbleUVIntegrand_uniformContinuous L hL ω p)
    (referenceDensityBubbleUVIntegrand_integrableOn L hL ω p)
    hB hM hF
    (referenceDensityBubbleUVIntegrandSeq_eventually_uniform L ω p)

private theorem referenceDensityHalfShiftedComplexRiemannSumSeq_eq_finiteSum
    (s : Set (Fin 2 → ℝ)) (F : ℕ → (Fin 2 → ℝ) → ℂ) (n : ℕ)
    [Fintype ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ •
      (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))))] :
    referenceDensityHalfShiftedComplexRiemannSumSeq s F n =
      ((∑ x : ↑(s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ •
          (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))),
          F n (x.1 + referenceDensityHalfCellShift n)) /
        (((n + 1) ^ 2 : ℕ) : ℂ)) := by
  classical
  let S := s ∩ (((n + 1 : ℕ) : ℝ)⁻¹ •
    (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))
  let g : ↑S → ℂ := fun x => F n (x.1 + referenceDensityHalfCellShift n)
  let d : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
  have hsplit :
      ((∑ x : ↑S, (g x).re : ℝ) : ℂ) +
        Complex.I * ((∑ x : ↑S, (g x).im : ℝ) : ℂ) =
          ∑ x : ↑S, g x := by
    apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum, g]
  have hratio :
      (((∑ x : ↑S, (g x).re) / d : ℝ) : ℂ) +
        Complex.I * (((∑ x : ↑S, (g x).im) / d : ℝ) : ℂ) =
          (∑ x : ↑S, g x) / (d : ℂ) := by
    rw [Complex.ofReal_div]
    rw [← hsplit]
    rw [Complex.ofReal_div]
    ring
  simp only [referenceDensityHalfShiftedComplexRiemannSumSeq,
    referenceDensityHalfShiftedRiemannSumSeq, tsum_fintype]
  simpa [d, Nat.cast_pow, Finset.sum_div] using hratio

/-- The torus half-shifted cell center is the Riemann sample point attached to its integer mode. -/
theorem referenceDensityTorusModeRiemannCenter_eq_base_add_halfShift
    (N : ℕ) (k : ℤ × ℤ) :
    referenceDensityTorusModeRiemannCenter N k =
      referenceDensityTorusModeRiemannBase N k +
        referenceDensityHalfCellShift (referenceDensityTorusBubbleRiemannIndex N) := rfl

/-- The physical momentum of an antiperiodic mode equals the Riemann center after scaling. -/
theorem referenceDensityBubbleUVCoordinate_center_eq_scaledMode
    (L : ℝ) (N : ℕ) (k : ℤ × ℤ) :
    referenceDensityBubbleUVCoordinate L (referenceDensityTorusModeRiemannCenter N k) =
      referenceDensityScaledModeMomentum L N k := by
  apply Prod.ext <;>
    simp [referenceDensityBubbleUVCoordinate, referenceDensityScaledModeMomentum_eq_riemannCenter,
      Prod.smul_mk]

/-- Evaluation of the varying integrand at an antiperiodic sample point is exactly the rescaled
cutoff-difference term with the bounded inverse regularization. -/
theorem referenceDensityBubbleUVIntegrandSeq_at_torusCenter
    (L : ℝ) (N : ℕ) (ω : Bool) (p k : ℤ × ℤ) :
    referenceDensityBubbleUVIntegrandSeq L ω p
        (referenceDensityTorusBubbleRiemannIndex N)
        (referenceDensityTorusModeRiemannCenter N k) =
      (honeycombShellCutoff (referenceDensityScaledModeMomentum L N k) : ℂ) *
        (referenceDensityBubbleUVDifference L
          (referenceDensityTorusBubbleRiemannIndex N) p
          (referenceDensityScaledModeMomentum L N k) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω
            (referenceDensityScaledModeMomentum L N k) := by
  simp [referenceDensityBubbleUVIntegrandSeq,
    referenceDensityBubbleUVCoordinate_center_eq_scaledMode]

/-- Adding one to the Riemann index recovers the UV scale. -/
theorem referenceDensityTorusBubbleRiemannIndex_add_one (N : ℕ) :
    referenceDensityTorusBubbleRiemannIndex N + 1 = 2 ^ N := by
  unfold referenceDensityTorusBubbleRiemannIndex
  have hp : 0 < 2 ^ N := by positivity
  exact Nat.sub_add_cancel (Nat.succ_le_iff.mpr hp)

/-- The unshifted Riemann coordinate is exactly the scaled-lattice point of its mode. -/
theorem referenceDensityTorusModeRiemannBase_eq_scaledRiemannPoint (N : ℕ)
    (k : ℤ × ℤ) :
    referenceDensityTorusModeRiemannBase N k =
      referenceDensityScaledRiemannPoint ((2 ^ N : ℕ) : ℝ) k := by
  simp [referenceDensityTorusModeRiemannBase, referenceDensityScaledRiemannPoint]

private theorem referenceDensityHalfCellShift_abs_le_half (n : ℕ) (i : Fin 2) :
    |referenceDensityHalfCellShift n i| ≤ (1 / 2 : ℝ) := by
  have hn : 1 ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hcoef : 0 ≤ (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ∧
      (2 * ((n + 1 : ℕ) : ℝ))⁻¹ ≤ (1 / 2 : ℝ) := by
    constructor
    · positivity
    · have hden : 2 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by nlinarith
      have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hden
      simpa [one_div] using hdiv
  rw [referenceDensityHalfCellShift]
  simp only [smul_eq_mul, Pi.smul_apply, smul_eq_mul, mul_one]
  exact abs_le.mpr ⟨by linarith [hcoef.1], by linarith [hcoef.2]⟩

/-- Every retained antiperiodic mode has its unshifted scaled-lattice coordinate inside the fixed
Riemann square. -/
theorem referenceDensityTorusModeRiemannBase_mem_box_of_retained
    (L : ℝ) (hL : 0 < L) (N : ℕ) (k : ReferenceDensityRetainedMode L hL N) :
    referenceDensityTorusModeRiemannBase N k.1 ∈ referenceDensityBubbleUVBox L := by
  have hcut : honeycombShellCutoff (referenceDensityScaledModeMomentum L N k.1) ≠ 0 := by
    rw [← referenceDensityCutoffMultiplier_eq_scaled]
    exact k.2
  have hrad : momentumNorm (referenceDensityScaledModeMomentum L N k.1) < 2 := by
    by_contra h
    apply hcut
    exact honeycombShellCutoff_zero _ (le_of_not_gt h)
  let c : ℝ := 2 * Real.pi / L
  have hc : 0 < c := by dsimp [c]; exact div_pos (by positivity) hL
  have hcL : c * L = 2 * Real.pi := by
    dsimp [c]
    field_simp [ne_of_gt hL]
  let y : ℝ × ℝ :=
    (referenceDensityTorusModeRiemannCenter N k.1 0,
      referenceDensityTorusModeRiemannCenter N k.1 1)
  have hscaled : referenceDensityScaledModeMomentum L N k.1 = c • y := by
    rw [referenceDensityScaledModeMomentum_eq_riemannCenter]
  have hnormScale : momentumNorm (c • y) = c * momentumNorm y := by
    change momentumNorm (c * y.1, c * y.2) = _
    exact momentumNorm_scale y c hc
  have hnormLt : momentumNorm y < L := by
    have hprod : c * momentumNorm y < 2 := by
      rw [← hnormScale, ← hscaled]
      exact hrad
    have hpi : 2 < 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    have hprodL : 2 < c * L := by rw [hcL]; exact hpi
    have hcmp : c * momentumNorm y < c * L := hprod.trans hprodL
    exact (mul_lt_mul_iff_of_pos_left hc).mp hcmp
  have hcoordinateBound (i : Fin 2) :
      |referenceDensityTorusModeRiemannBase N k.1 i| < L + 1 := by
    fin_cases i
    · have hcenter := referenceDensityAbsCoord_le_momentumNorm y
      have heq := congrFun
        (referenceDensityTorusModeRiemannCenter_eq_base_add_halfShift N k.1) 0
      have hbase : referenceDensityTorusModeRiemannBase N k.1 0 =
          referenceDensityTorusModeRiemannCenter N k.1 0 -
            referenceDensityHalfCellShift (referenceDensityTorusBubbleRiemannIndex N) 0 := by
        dsimp at heq ⊢
        linarith
      have hshift := referenceDensityHalfCellShift_abs_le_half
        (referenceDensityTorusBubbleRiemannIndex N) 0
      have habs : |referenceDensityTorusModeRiemannBase N k.1 0| ≤
          momentumNorm y + (1 / 2 : ℝ) := by
        rw [hbase]
        calc
          _ ≤ |referenceDensityTorusModeRiemannCenter N k.1 0| +
              |referenceDensityHalfCellShift (referenceDensityTorusBubbleRiemannIndex N) 0| :=
            abs_sub _ _
          _ ≤ momentumNorm y + (1 / 2 : ℝ) := add_le_add hcenter.1 hshift
      exact lt_of_le_of_lt habs (by linarith)
    · have hcenter := referenceDensityAbsCoord_le_momentumNorm y
      have heq := congrFun
        (referenceDensityTorusModeRiemannCenter_eq_base_add_halfShift N k.1) 1
      have hbase : referenceDensityTorusModeRiemannBase N k.1 1 =
          referenceDensityTorusModeRiemannCenter N k.1 1 -
            referenceDensityHalfCellShift (referenceDensityTorusBubbleRiemannIndex N) 1 := by
        dsimp at heq ⊢
        linarith
      have hshift := referenceDensityHalfCellShift_abs_le_half
        (referenceDensityTorusBubbleRiemannIndex N) 1
      have habs : |referenceDensityTorusModeRiemannBase N k.1 1| ≤
          momentumNorm y + (1 / 2 : ℝ) := by
        rw [hbase]
        calc
          _ ≤ |referenceDensityTorusModeRiemannCenter N k.1 1| +
              |referenceDensityHalfCellShift (referenceDensityTorusBubbleRiemannIndex N) 1| :=
            abs_sub _ _
          _ ≤ momentumNorm y + (1 / 2 : ℝ) := add_le_add hcenter.2 hshift
      exact lt_of_le_of_lt habs (by linarith)
  change referenceDensityTorusModeRiemannBase N k.1 ∈
    Set.Icc (fun _ : Fin 2 => -(L + 1)) (fun _ : Fin 2 => L + 1)
  rw [Set.mem_Icc]
  constructor
  · intro i
    exact (abs_lt.mp (hcoordinateBound i)).1.le
  · intro i
    exact (abs_lt.mp (hcoordinateBound i)).2.le

/-- Integer torus modes whose unshifted Riemann points lie in the fixed integration square. -/
def referenceDensityTorusModeRiemannBox (L : ℝ) (N : ℕ) : Set (ℤ × ℤ) :=
  {k | referenceDensityTorusModeRiemannBase N k ∈ referenceDensityBubbleUVBox L}

private theorem referenceDensityTorusModeRiemannBox_finite (L : ℝ) (hL : 0 < L)
    (N : ℕ) : (referenceDensityTorusModeRiemannBox L N).Finite := by
  classical
  let m : ℝ := ((2 ^ N : ℕ) : ℝ)
  have hm : m ≠ 0 := by dsimp [m]; positivity
  have hregion : (referenceDensityBubbleUVBox L ∩
      (m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))).Finite := by
    dsimp [m]
    exact referenceDensityBubbleUVBox_scaledRegion_finite L hL N
  let R : Set (Fin 2 → ℝ) := referenceDensityBubbleUVBox L ∩
    (m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))
  let E₀ := referenceDensityScaledRiemannRegionEquiv m hm
    (referenceDensityBubbleUVBox L)
  let E₁ : {k : ℤ × ℤ //
      referenceDensityScaledRiemannPoint m k ∈ referenceDensityBubbleUVBox L} ≃
      {k : ℤ × ℤ // k ∈ referenceDensityTorusModeRiemannBox L N} :=
    Equiv.subtypeEquivRight (fun k => by
      change referenceDensityScaledRiemannPoint m k ∈ referenceDensityBubbleUVBox L ↔
        referenceDensityTorusModeRiemannBase N k ∈ referenceDensityBubbleUVBox L
      rw [referenceDensityTorusModeRiemannBase_eq_scaledRiemannPoint])
  let E := E₀.trans E₁
  letI : Finite ↑R := hregion.to_subtype
  exact Finite.of_equiv _ E

private theorem referenceDensityBubbleUVRiemannSum_eq_boundedModeSum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (p : ℤ × ℤ)
    [modeBoxFintype : Fintype {k : ℤ × ℤ //
      k ∈ referenceDensityTorusModeRiemannBox L N}] :
    referenceDensityHalfShiftedComplexRiemannSumSeq (referenceDensityBubbleUVBox L)
        (referenceDensityBubbleUVIntegrandSeq L ω p)
        (referenceDensityTorusBubbleRiemannIndex N) =
      (∑ k : {k : ℤ × ℤ // k ∈ referenceDensityTorusModeRiemannBox L N},
        referenceDensityBubbleUVIntegrandSeq L ω p
          (referenceDensityTorusBubbleRiemannIndex N)
          (referenceDensityTorusModeRiemannBase N k +
            referenceDensityHalfCellShift (referenceDensityTorusBubbleRiemannIndex N))) /
        (((referenceDensityTorusBubbleRiemannIndex N + 1) ^ 2 : ℕ) : ℂ) := by
  classical
  let idx := referenceDensityTorusBubbleRiemannIndex N
  let m : ℝ := ((idx + 1 : ℕ) : ℝ)
  have hidx : idx + 1 = 2 ^ N := referenceDensityTorusBubbleRiemannIndex_add_one N
  have hm : m ≠ 0 := by dsimp [m]; positivity
  have hmPow : m = ((2 ^ N : ℕ) : ℝ) := by
    dsimp [m]
    exact_mod_cast hidx
  have hregion : (referenceDensityBubbleUVBox L ∩
      (m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))).Finite := by
    rw [hmPow]
    exact referenceDensityBubbleUVBox_scaledRegion_finite L hL N
  let R : Set (Fin 2 → ℝ) := referenceDensityBubbleUVBox L ∩
    (m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ)))
  let T : Set (ℤ × ℤ) := referenceDensityTorusModeRiemannBox L N
  letI : Fintype ↑T := modeBoxFintype
  let E₀ := referenceDensityScaledRiemannRegionEquiv m hm (referenceDensityBubbleUVBox L)
  have hbasepoint (k : ℤ × ℤ) :
      referenceDensityTorusModeRiemannBase N k =
        referenceDensityScaledRiemannPoint m k := by
    rw [referenceDensityTorusModeRiemannBase_eq_scaledRiemannPoint, ← hmPow]
  let E₁ : {k : ℤ × ℤ // referenceDensityScaledRiemannPoint m k ∈
      referenceDensityBubbleUVBox L} ≃ {k : ℤ × ℤ // k ∈ T} :=
    Equiv.subtypeEquivRight (fun k => by
      change referenceDensityScaledRiemannPoint m k ∈ referenceDensityBubbleUVBox L ↔
        referenceDensityTorusModeRiemannBase N k ∈ referenceDensityBubbleUVBox L
      rw [hbasepoint])
  let E := E₀.trans E₁
  letI : Finite ↑R := hregion.to_subtype
  letI : Fintype ↑R := Fintype.ofFinite _
  have hpoint (x : ↑R) :
      referenceDensityTorusModeRiemannBase N (E x).1 = x.1 := by
    have hpoint₀ : referenceDensityScaledRiemannPoint m (E₀ x).1 = x.1 := by
      let e := referenceDensityScaledRiemannIntPairEquiv m hm
      let xL : {z : Fin 2 → ℝ // z ∈
          m⁻¹ • (ReferenceDensityRiemannLattice : Set (Fin 2 → ℝ))} :=
        ⟨x.1, x.2.2⟩
      have hE₀ : (E₀ x).1 = e xL := by
        change e xL = e xL
        rfl
      have hsymm : (e.symm ((E₀ x).1)).1 = x.1 := by
        rw [hE₀]
        exact congrArg Subtype.val (e.symm_apply_apply xL)
      have hpointSymm : referenceDensityScaledRiemannPoint m (E₀ x).1 =
          (e.symm ((E₀ x).1)).1 := by
        exact (referenceDensityScaledRiemannIntPairEquiv_symm_apply m hm
          (E₀ x).1).symm
      calc
        referenceDensityScaledRiemannPoint m (E₀ x).1 =
            (e.symm ((E₀ x).1)).1 := hpointSymm
        _ = x.1 := hsymm
    have hmode : (E x).1 = (E₀ x).1 := by rfl
    rw [hmode, hbasepoint]
    exact hpoint₀
  let f : ↑T → ℂ := fun k =>
    referenceDensityBubbleUVIntegrandSeq L ω p idx
      (referenceDensityTorusModeRiemannBase N k.1 +
        referenceDensityHalfCellShift idx)
  have hsum :
      (∑ x : ↑R, referenceDensityBubbleUVIntegrandSeq L ω p idx
        (x.1 + referenceDensityHalfCellShift idx)) =
        ∑ k : ↑T, f k := by
    calc
      _ = ∑ x : ↑R, f (E x) := by
        apply Fintype.sum_congr
        intro x
        simp only [f]
        rw [← hpoint x]
      _ = _ := Equiv.sum_comp E f
  have hcomplex := referenceDensityHalfShiftedComplexRiemannSumSeq_eq_finiteSum
    (referenceDensityBubbleUVBox L) (referenceDensityBubbleUVIntegrandSeq L ω p) idx
  have hsum' := congrArg
    (fun z : ℂ => z / (((idx + 1) ^ 2 : ℕ) : ℂ)) hsum
  rw [hcomplex]
  change
    (∑ x : ↑R, referenceDensityBubbleUVIntegrandSeq L ω p idx
        (x.1 + referenceDensityHalfCellShift idx)) /
        (((idx + 1) ^ 2 : ℕ) : ℂ) =
      (∑ k : ↑T, f k) / (((idx + 1) ^ 2 : ℕ) : ℂ)
  exact hsum'

private theorem referenceDensityBubbleUVRiemannSum_eq_retainedModeSum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    referenceDensityHalfShiftedComplexRiemannSumSeq (referenceDensityBubbleUVBox L)
        (referenceDensityBubbleUVIntegrandSeq L ω p)
        (referenceDensityTorusBubbleRiemannIndex N) =
      (∑ k : ReferenceDensityRetainedMode L hL N,
        (honeycombShellCutoff (referenceDensityScaledModeMomentum L N k.1) : ℂ) *
          (referenceDensityBubbleUVDifference L
            (referenceDensityTorusBubbleRiemannIndex N) p
            (referenceDensityScaledModeMomentum L N k.1) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω
            (referenceDensityScaledModeMomentum L N k.1)) /
        (((referenceDensityTorusBubbleRiemannIndex N + 1) ^ 2 : ℕ) : ℂ) := by
  classical
  letI : Fintype {k : ℤ × ℤ // k ∈ referenceDensityTorusModeRiemannBox L N} :=
    (referenceDensityTorusModeRiemannBox_finite L hL N).fintype
  let B := {k : ℤ × ℤ // k ∈ referenceDensityTorusModeRiemannBox L N}
  let U : Set B := {k | k.1 ∈ referenceDensityRetainedModeSet L N}
  let f : B → ℂ := fun k =>
    referenceDensityBubbleUVIntegrandSeq L ω p
      (referenceDensityTorusBubbleRiemannIndex N)
      (referenceDensityTorusModeRiemannBase N k.1 +
        referenceDensityHalfCellShift (referenceDensityTorusBubbleRiemannIndex N))
  have hsample (k : B) :
      f k =
        (honeycombShellCutoff (referenceDensityScaledModeMomentum L N k.1) : ℂ) *
          (referenceDensityBubbleUVDifference L
            (referenceDensityTorusBubbleRiemannIndex N) p
            (referenceDensityScaledModeMomentum L N k.1) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω
            (referenceDensityScaledModeMomentum L N k.1) := by
    simpa [f, referenceDensityTorusModeRiemannCenter] using
      referenceDensityBubbleUVIntegrandSeq_at_torusCenter L N ω p k.1
  have hzero (k : B) (hk : k.1 ∉ referenceDensityRetainedModeSet L N) : f k = 0 := by
    have hcut : honeycombShellCutoff
        (referenceDensityScaledModeMomentum L N k.1) = 0 := by
      have hmult : referenceDensityCutoffMultiplier L N k.1 = 0 := by
        exact not_ne_iff.mp hk
      rw [← referenceDensityCutoffMultiplier_eq_scaled]
      exact hmult
    rw [hsample k, hcut]
    simp
  have hfiltered :
      (∑ k : B, f k) = ∑ k : ↑U, f k.1 := by
    calc
      _ = ∑ k : B, if k.1 ∈ referenceDensityRetainedModeSet L N then f k else 0 := by
        apply Fintype.sum_congr
        intro k
        by_cases hk : k.1 ∈ referenceDensityRetainedModeSet L N
        · simp [hk]
        · simp [hk, hzero k hk]
      _ = _ := by
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (by simp [U]) _
  let E : ReferenceDensityRetainedMode L hL N ≃ ↑U :=
    { toFun := fun k => ⟨⟨k.1,
          referenceDensityTorusModeRiemannBase_mem_box_of_retained L hL N k⟩, k.2⟩
      invFun := fun k => ⟨k.1.1, k.2⟩
      left_inv := by intro k; apply Subtype.ext; rfl
      right_inv := by intro k; apply Subtype.ext; apply Subtype.ext; rfl }
  let fU : ↑U → ℂ := fun k => f k.1
  have hreindex :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        (honeycombShellCutoff (referenceDensityScaledModeMomentum L N k.1) : ℂ) *
          (referenceDensityBubbleUVDifference L
            (referenceDensityTorusBubbleRiemannIndex N) p
            (referenceDensityScaledModeMomentum L N k.1) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω
            (referenceDensityScaledModeMomentum L N k.1)) =
        ∑ k : ↑U, f k.1 := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N, fU (E k) := by
        apply Fintype.sum_congr
        intro k
        have hk : (E k).1.1 = k.1 := rfl
        simpa [fU, hk] using (hsample (E k).1).symm
      _ = _ := Equiv.sum_comp E fU
  rw [referenceDensityBubbleUVRiemannSum_eq_boundedModeSum L hL N ω p, hfiltered]
  congr 1
  exact hreindex.symm

/-- For a fixed external momentum and all sufficiently fine meshes, the finite torus bubble is
exactly its half-shifted Riemann sum, up to the external Dirac factor and the area normalization.
The small-mesh condition keeps the difference quotient zero at the regularized origin. -/
theorem referenceDensityTorusBubble_eq_UVRiemannSum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (p : ℤ × ℤ)
    (hp : p ≠ (0, 0))
    (hsmall : (((referenceDensityTorusBubbleRiemannIndex N + 1 : ℕ) : ℝ)⁻¹) *
      momentumNorm (referenceDensityPeriodicMomentum L p) ≤ 1 / 2) :
    referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) *
        referenceDensityTorusBubble L hL N ω p =
      ((L : ℂ) ^ 2)⁻¹ *
        referenceDensityHalfShiftedComplexRiemannSumSeq
          (referenceDensityBubbleUVBox L) (referenceDensityBubbleUVIntegrandSeq L ω p)
          (referenceDensityTorusBubbleRiemannIndex N) := by
  classical
  let n := referenceDensityTorusBubbleRiemannIndex N
  have hn : n + 1 = 2 ^ N := referenceDensityTorusBubbleRiemannIndex_add_one N
  have hscaleR : referenceDensityPhysicalCutoffScale N = ((n + 1 : ℕ) : ℝ) := by
    dsimp [referenceDensityPhysicalCutoffScale, referenceDensityUVScale, n]
    exact_mod_cast hn.symm
  have hscaleC : (referenceDensityPhysicalCutoffScale N : ℂ) =
      ((n + 1 : ℕ) : ℂ) := by
    exact_mod_cast hscaleR
  have hscaleInvC : (referenceDensityPhysicalCutoffScale N : ℂ)⁻¹ =
      (((n + 1 : ℕ) : ℂ)⁻¹) := by
    rw [hscaleC]
  have hscaleInvR : (referenceDensityPhysicalCutoffScale N)⁻¹ =
      (((n + 1 : ℕ) : ℝ)⁻¹) := by
    rw [hscaleR]
  let term : ReferenceDensityRetainedMode L hL N → ℂ := fun k =>
    (honeycombShellCutoff (referenceDensityScaledModeMomentum L N k.1) : ℂ) *
      (referenceDensityBubbleUVDifference L n p
        (referenceDensityScaledModeMomentum L N k.1) : ℂ) *
      referenceDensityBubbleRegularizedInverse ω (referenceDensityScaledModeMomentum L N k.1)
  let wardTerm : ReferenceDensityRetainedMode L hL N → ℂ := fun k =>
    (honeycombShellCutoff (referenceDensityScaledModeMomentum L N k.1) : ℂ) *
      ((honeycombShellCutoff
          (referenceDensityScaledModeMomentum L N k.1 +
            (referenceDensityPhysicalCutoffScale N)⁻¹ •
              referenceDensityPeriodicMomentum L p) : ℂ) -
        (honeycombShellCutoff
          (referenceDensityScaledModeMomentum L N k.1 -
            (referenceDensityPhysicalCutoffScale N)⁻¹ •
              referenceDensityPeriodicMomentum L p) : ℂ)) /
        referenceDensityDiracDispersion ω
          (referenceDensityScaledTorusMomentum L N k.1)
  have hterm (k : ReferenceDensityRetainedMode L hL N) :
      (((n + 1 : ℕ) : ℂ)⁻¹) * term k = wardTerm k := by
    have h := referenceDensityBubbleUVQuotientTerm_eq_scaledWardTerm
      L n ω p (referenceDensityScaledModeMomentum L N k.1) (by simpa [n] using hsmall)
    calc
      (((n + 1 : ℕ) : ℂ)⁻¹) * term k =
          (((n + 1 : ℕ) : ℂ)⁻¹) *
            ((honeycombShellCutoff (referenceDensityScaledModeMomentum L N k.1) : ℂ) *
              (referenceDensityBubbleUVDifference L n p
                (referenceDensityScaledModeMomentum L N k.1) : ℂ) *
              referenceDensityBubbleRegularizedInverse ω
                (referenceDensityScaledModeMomentum L N k.1)) := by rfl
      _ = wardTerm k := by
        simpa [wardTerm, referenceDensityScaledTorusMomentum,
          hscaleInvR, mul_assoc] using h
  have hsum :
      (∑ k : ReferenceDensityRetainedMode L hL N, wardTerm k) =
        (((n + 1 : ℕ) : ℂ)⁻¹) *
          ∑ k : ReferenceDensityRetainedMode L hL N, term k := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          (((n + 1 : ℕ) : ℂ)⁻¹) * term k := by
            apply Fintype.sum_congr
            intro k
            exact (hterm k).symm
      _ = _ := by rw [Finset.mul_sum]
  rw [referenceDensityTorusBubble_rescaledProfileDifference L hL N ω p hp]
  rw [show (∑ k : ReferenceDensityRetainedMode L hL N, wardTerm k) =
      (((n + 1 : ℕ) : ℂ)⁻¹) *
        ∑ k : ReferenceDensityRetainedMode L hL N, term k from hsum]
  rw [hscaleInvC]
  have hRiemann := referenceDensityBubbleUVRiemannSum_eq_retainedModeSum L hL N ω p
  have hRiemann' :
      referenceDensityHalfShiftedComplexRiemannSumSeq
          (referenceDensityBubbleUVBox L) (referenceDensityBubbleUVIntegrandSeq L ω p) n =
        (∑ k : ReferenceDensityRetainedMode L hL N, term k) /
          (((n + 1) ^ 2 : ℕ) : ℂ) := by
    simpa [term, n, ReferenceDensityRetainedMode] using hRiemann
  rw [hRiemann']
  have hscalar (S : ℂ) :
      (((n + 1 : ℕ) : ℂ)⁻¹) * ((((n + 1 : ℕ) : ℂ)⁻¹) * S) =
        S / (((n + 1) ^ 2 : ℕ) : ℂ) := by
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp [hne]
    push_cast
    ring
  calc
    _ = ((L : ℂ) ^ 2)⁻¹ *
        ((((n + 1 : ℕ) : ℂ)⁻¹) *
          ((((n + 1 : ℕ) : ℂ)⁻¹) *
            ∑ k : ReferenceDensityRetainedMode L hL N, term k)) := by ring
    _ = ((L : ℂ) ^ 2)⁻¹ *
        ((∑ k : ReferenceDensityRetainedMode L hL N, term k) /
          (((n + 1) ^ 2 : ℕ) : ℂ)) := by rw [hscalar]

/-- The normalized finite torus bubble converges, after multiplication by the external Dirac
symbol, to the transition-annulus integral. The exact finite-sum identity applies eventually
because the external momentum shift is smaller than the inner cutoff radius. -/
theorem referenceDensityTorusBubbleDirac_mul_tendsto_UVIntegral
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    Tendsto
      (fun N => referenceDensityDiracDispersion ω
          (referenceDensityPeriodicComplexMomentum L p) *
        referenceDensityTorusBubble L hL N ω p)
      atTop
      (𝓝 (((L : ℂ) ^ 2)⁻¹ *
        (∫ z in referenceDensityBubbleUVBox L, referenceDensityBubbleUVIntegrand L ω p z))) := by
  let M := momentumNorm (referenceDensityPeriodicMomentum L p)
  have hpow : Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmeshBound : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ^ N * M < 1 / 2 := by
    have hscaled := hpow.mul_const M
    have hzero : 0 * M < (1 / 2 : ℝ) := by norm_num
    exact hscaled.eventually (Iio_mem_nhds hzero)
  have hmesh (N : ℕ) :
      (((referenceDensityTorusBubbleRiemannIndex N + 1 : ℕ) : ℝ)⁻¹) =
        (1 / 2 : ℝ) ^ N := by
    rw [referenceDensityTorusBubbleRiemannIndex_add_one]
    norm_cast
    induction N with
    | zero => norm_num
    | succ N ih =>
        rw [pow_succ, pow_succ, ← ih]
        field_simp
        norm_cast
  have hsmall : ∀ᶠ N : ℕ in atTop,
      (((referenceDensityTorusBubbleRiemannIndex N + 1 : ℕ) : ℝ)⁻¹) *
        momentumNorm (referenceDensityPeriodicMomentum L p) ≤ 1 / 2 := by
    filter_upwards [hmeshBound] with N hN
    rw [hmesh N]
    exact le_of_lt (by simpa [M] using hN)
  have honePow : ∀ N : ℕ, 1 ≤ 2 ^ N := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
        rw [pow_succ]
        omega
  have hpowLower : ∀ N : ℕ, N + 1 ≤ 2 ^ N := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
        calc
          Nat.succ N + 1 ≤ 2 ^ N + 1 := Nat.succ_le_succ ih
          _ ≤ 2 ^ N + 2 ^ N := Nat.add_le_add_left (honePow N) _
          _ = 2 ^ Nat.succ N := by rw [pow_succ]; omega
  have hindexLower (N : ℕ) :
      N ≤ referenceDensityTorusBubbleRiemannIndex N := by
    have hN := hpowLower N
    dsimp [referenceDensityTorusBubbleRiemannIndex]
    omega
  have hindex : Tendsto referenceDensityTorusBubbleRiemannIndex atTop atTop :=
    tendsto_atTop_mono hindexLower tendsto_id
  have hRiemann := referenceDensityBubbleUVRiemannSum_tendsto_integral L hL ω p
  have hRiemannIndex := hRiemann.comp hindex
  have hscaled := Tendsto.const_mul (((L : ℂ) ^ 2)⁻¹) hRiemannIndex
  have heq : ∀ᶠ N : ℕ in atTop,
      referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) *
          referenceDensityTorusBubble L hL N ω p =
        ((L : ℂ) ^ 2)⁻¹ *
          referenceDensityHalfShiftedComplexRiemannSumSeq
            (referenceDensityBubbleUVBox L) (referenceDensityBubbleUVIntegrandSeq L ω p)
            (referenceDensityTorusBubbleRiemannIndex N) := by
    filter_upwards [hsmall] with N hN
    exact referenceDensityTorusBubble_eq_UVRiemannSum L hL N ω p hp hN
  apply Tendsto.congr'
    (f₁ := fun N => ((L : ℂ) ^ 2)⁻¹ *
      referenceDensityHalfShiftedComplexRiemannSumSeq
        (referenceDensityBubbleUVBox L) (referenceDensityBubbleUVIntegrandSeq L ω p)
        (referenceDensityTorusBubbleRiemannIndex N))
    ?_ hscaled
  filter_upwards [heq] with N hN
  exact hN.symm

/-- The finite torus bubble itself converges to the UV integral divided by the external Dirac
symbol. The nonzero external momentum hypothesis is exactly what makes this division legitimate. -/
theorem referenceDensityTorusBubble_tendsto_UVIntegral_ratio
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    Tendsto (fun N => referenceDensityTorusBubble L hL N ω p) atTop
      (𝓝 (((L : ℂ) ^ 2)⁻¹ *
        (∫ z in referenceDensityBubbleUVBox L, referenceDensityBubbleUVIntegrand L ω p z) /
        referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p))) := by
  let D := referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p)
  have hD : D ≠ 0 := by
    exact referenceDensityPeriodicDiracDispersion_ne_zero L hL ω hp
  have hmul := referenceDensityTorusBubbleDirac_mul_tendsto_UVIntegral L hL ω p hp
  have hdiv := hmul.div_const D
  apply Tendsto.congr' (f₁ := fun N =>
    (D * referenceDensityTorusBubble L hL N ω p) / D) ?_ hdiv
  filter_upwards [Filter.Eventually.of_forall (fun N : ℕ => by
    change (D * referenceDensityTorusBubble L hL N ω p) / D =
      referenceDensityTorusBubble L hL N ω p
    field_simp [hD])] with N hN
  simpa [D] using hN

/-! ### Supporting statements — sample alignment

```lean
theorem referenceDensityTorusModeRiemannCenter_eq_base_add_halfShift
    (N : ℕ) (k : ℤ × ℤ) :
    referenceDensityTorusModeRiemannCenter N k =
      referenceDensityTorusModeRiemannBase N k +
        referenceDensityHalfCellShift (referenceDensityTorusBubbleRiemannIndex N)

theorem referenceDensityBubbleUVCoordinate_center_eq_scaledMode
    (L : ℝ) (N : ℕ) (k : ℤ × ℤ) :
    referenceDensityBubbleUVCoordinate L (referenceDensityTorusModeRiemannCenter N k) =
      referenceDensityScaledModeMomentum L N k

theorem referenceDensityBubbleUVIntegrandSeq_at_torusCenter
    (L : ℝ) (N : ℕ) (ω : Bool) (p k : ℤ × ℤ) :
    referenceDensityBubbleUVIntegrandSeq L ω p
        (referenceDensityTorusBubbleRiemannIndex N)
        (referenceDensityTorusModeRiemannCenter N k) =
      (honeycombShellCutoff (referenceDensityScaledModeMomentum L N k) : ℂ) *
        (referenceDensityBubbleUVDifference L
          (referenceDensityTorusBubbleRiemannIndex N) p
          (referenceDensityScaledModeMomentum L N k) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω
            (referenceDensityScaledModeMomentum L N k)
```

- The declarations identify the antiperiodic half-shifted sample with the physical UV-scaled
  mode and evaluate the varying integrand there.
- These identities are the carrier-alignment inputs to the finite-sum reindexing.
 -/

/-! ### Cutoff-difference Riemann limit

```lean
theorem referenceDensityBubbleUVRiemannSum_tendsto_integral (L : ℝ) (hL : 0 < L)
    (ω : Bool) (p : ℤ × ℤ) :
    Tendsto
      (referenceDensityHalfShiftedComplexRiemannSumSeq (referenceDensityBubbleUVBox L)
        (referenceDensityBubbleUVIntegrandSeq L ω p))
      atTop
      (𝓝 (∫ z in referenceDensityBubbleUVBox L,
        referenceDensityBubbleUVIntegrand L ω p z))
```

- Torus size: `L` and `hL` fix the physical momentum mesh.
- Chirality and external mode: `ω` and `p` select the Dirac inverse and the cutoff shift.
- Integrands: the sequence is the rescaled centered cutoff difference; the limit is its
  directional-derivative profile.
- Conclusion: the actual half-shifted Riemann sums converge to the integral on the fixed square.
  Identification of that integral with the explicit bubble multiplier remains a separate step.
 -/

/-! ### Supporting statement — exact finite bubble/Riemann-sum identification

```lean
theorem referenceDensityTorusBubble_eq_UVRiemannSum
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool) (p : ℤ × ℤ)
    (hp : p ≠ (0, 0))
    (hsmall : (((referenceDensityTorusBubbleRiemannIndex N + 1 : ℕ) : ℝ)⁻¹) *
      momentumNorm (referenceDensityPeriodicMomentum L p) ≤ 1 / 2) :
    referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p) *
        referenceDensityTorusBubble L hL N ω p =
      ((L : ℂ) ^ 2)⁻¹ *
        referenceDensityHalfShiftedComplexRiemannSumSeq
          (referenceDensityBubbleUVBox L) (referenceDensityBubbleUVIntegrandSeq L ω p)
          (referenceDensityTorusBubbleRiemannIndex N)
```

- Torus size and cutoff: `L`, `hL`, and `N` select the finite torus bubble and Riemann mesh.
- Chirality and external mode: `ω`, `p`, and `hp` give the nonzero external momentum required
  by the finite Ward identity.
- Mesh condition: `hsmall` makes the centered cutoff difference vanish in the regularized inner
  disk for every retained sample.
- Conclusion: the finite Ward sum equals the half-shifted Riemann sum with area normalization.
 -/

/-! ### Supporting statement — UV integral limit of the external-Dirac-weighted bubble

```lean
theorem referenceDensityTorusBubbleDirac_mul_tendsto_UVIntegral
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    Tendsto
      (fun N => referenceDensityDiracDispersion ω
          (referenceDensityPeriodicComplexMomentum L p) *
        referenceDensityTorusBubble L hL N ω p)
      atTop
      (𝓝 (((L : ℂ) ^ 2)⁻¹ *
        (∫ z in referenceDensityBubbleUVBox L, referenceDensityBubbleUVIntegrand L ω p z)))
```

- Torus size: `L` and `hL` fix the domain and physical momentum scale.
- Chirality and external mode: `ω`, `p`, and `hp` select the nonzero external Dirac multiplier.
- Conclusion: the weighted finite bubbles converge to the transition integral with the finite
  volume normalization.
 -/

/-! ### Bubble limit as an explicit integral quotient

```lean
theorem referenceDensityTorusBubble_tendsto_UVIntegral_ratio
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ (0, 0)) :
    Tendsto (fun N => referenceDensityTorusBubble L hL N ω p) atTop
      (𝓝 (((L : ℂ) ^ 2)⁻¹ *
        (∫ z in referenceDensityBubbleUVBox L, referenceDensityBubbleUVIntegrand L ω p z) /
        referenceDensityDiracDispersion ω (referenceDensityPeriodicComplexMomentum L p)))
```

- Torus size: `L` and `hL` fix the torus and its normalized measure.
- Chirality and external mode: `ω` and nonzero `p` select the Dirac symbols; `hp` supplies the
  nonvanishing premise needed to divide.
- Conclusion: the torus bubble converges to the UV profile integral divided by its external
  Dirac symbol. This statement gives no closed radial evaluation.
 -/

end TiltedIsing.Impl.RG
