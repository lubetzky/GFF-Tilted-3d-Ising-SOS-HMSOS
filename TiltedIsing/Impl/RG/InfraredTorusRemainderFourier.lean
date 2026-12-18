-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusImageGram
public import TiltedIsing.Impl.RG.InfraredCovarianceRemainderLattice
import Mathlib.Tactic

/-! # Fourier identification for the curvature remainder

Corollary 5.35 [`cor:infrared-torus`]; the proof of Corollary 5.35 [`cor:infrared-torus`]. The same actual image-sum construction
is used for the full and comparison covariances.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The linear shell symbol also vanishes outside the central chart. -/
theorem linearShellMultiplier_unitChart_boundary_zero (D : InfraredShellData)
    (j : ℕ) (flavor : Fin 2) (x : Fin 2 → ℝ)
    (hx : ∃ i, 1 / 2 ≤ |x i|) : infraredUnitChart (linearShellMultiplier D j flavor) x = 0 := by
  obtain ⟨i, hi⟩ := hx
  let q : ℝ × ℝ := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
  have hcomp : |2 * Real.pi * x i| ≤ momentumNorm q := by
    have hprod : ‖q‖ ≤ momentumNorm q := momentumProductNorm_le q
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with rfl | rfl
    · exact (le_max_left |q.1| |q.2|).trans hprod
    · exact (le_max_right |q.1| |q.2|).trans hprod
  have hlo : Real.pi ≤ momentumNorm q := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hcomp
    nlinarith [Real.pi_pos]
  apply linearShellMultiplier_eq_zero_of_not_mem_annulus D j flavor q
  intro hmem
  have hhi := hmem.2
  have hs := infraredScale_le_dStar D j
  have hchart := D.chart_radius
  linarith [D.dStar.property]

/-- Absolute convergence of the actual curvature remainder. -/
theorem shellCovarianceRemainder_summable_norm (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) :
    Summable (fun x : ℤ × ℤ => ‖shellCovariance D j flavor x - linearShellCovariance D j flavor x‖) := by
  obtain ⟨C, c, hC, hc, hb⟩ := shellCovarianceRemainder_uniform_weightedL1_zero D
  apply (hb j flavor).1.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  exact le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp (by positivity))

/-- The actual remainder's lattice Fourier series is the difference of
the actual full and linear multipliers. -/
theorem shellCovarianceRemainder_lattice_fourier (D : InfraredShellData)
    (j : ℕ) (flavor : Fin 2) (p : ℝ × ℝ)
    (hp : |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi) :
    (∑' z : ℤ × ℤ, (shellCovariance D j flavor z - linearShellCovariance D j flavor z) *
      Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) =
        shellMultiplier D j flavor p - linearShellMultiplier D j flavor p := by
  let m := fun q => shellMultiplier D j flavor q - linearShellMultiplier D j flavor q
  have he (z : ℤ × ℤ) : shellInverseFourierInterpolation m (z.1, z.2) =
      shellCovariance D j flavor z - linearShellCovariance D j flavor z := by
    rw [← shellCovarianceRemainderInterpolation_eq_inverseFourier,
      shellCovarianceRemainderInterpolation_at_lattice]
  have hs : Summable (fun z : ℤ × ℤ => shellInverseFourierInterpolation m (z.1, z.2)) := by
    simp_rw [he]
    exact (shellCovarianceRemainder_summable_norm D j flavor).of_norm
  have hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart m x = 0 := by
    intro x hx
    change infraredUnitChart (shellMultiplier D j flavor) x -
      infraredUnitChart (linearShellMultiplier D j flavor) x = 0
    rw [shellMultiplier_unitChart_boundary_zero D j flavor x hx,
      linearShellMultiplier_unitChart_boundary_zero D j flavor x hx, sub_self]
  simpa only [he] using infraredSymbol_lattice_fourier m
    ((shellMultiplier_contDiff D j flavor).continuous.sub
      (linearShellMultiplier_contDiff D j flavor).continuous) hz hs p hp

/-- Fourier identification of image sums for any kernel whose lattice
Fourier series is the specified symbol. This is a helper, with the
Fourier identity as an explicit proof ingredient. -/
theorem infraredTorusImageCovariance_fourier_of_lattice_fourier
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ x, ‖τ x‖ = 1)
    (f : ℤ × ℤ → ℂ) (hf : Summable (fun x => ‖f x‖)) (m : ℝ × ℝ → ℂ)
    (hfourier : ∀ p : ℝ × ℝ, |p.1| ≤ Real.pi ∧ |p.2| ≤ Real.pi →
      (∑' z : ℤ × ℤ, f z * Complex.exp (-Complex.I * (momentumPairing p (z.1, z.2) : ℂ))) = m p)
    (x : ℤ × ℤ) :
    infraredTorusImageCovariance Γ τ f x =
      (Fintype.card ((ℤ × ℤ) ⧸ Γ) : ℂ)⁻¹ * ∑ χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ,
        m (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) *
          Complex.exp (Complex.I * (momentumPairing
            (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) (x.1, x.2) : ℂ)) := by
  have hs : Summable (fun y => ‖τ y * f y‖) := by
    simpa only [norm_mul, hτ, one_mul] using hf
  have hcoef (χ : AddChar ((ℤ × ℤ) ⧸ Γ) ℂ) :
      (∑' y : ℤ × ℤ, τ y * f y * χ (-(y : (ℤ × ℤ) ⧸ Γ))) =
        m (infraredCharacterMomentum (infraredShiftedCharacter Γ τ χ)) := by
    let α := infraredShiftedCharacter Γ τ χ
    have hα (y : ℤ × ℤ) : ‖α y‖ = 1 := by
      simp only [α, infraredShiftedCharacter, AddChar.div_apply, AddChar.compAddMonoidHom_apply,
        map_neg, norm_mul, hτ, χ.norm_apply, mul_one]
    have he (y : ℤ × ℤ) : τ y * f y * χ (-(y : (ℤ × ℤ) ⧸ Γ)) =
        f y * Complex.exp (-Complex.I * (momentumPairing (infraredCharacterMomentum α) (y.1, y.2) : ℂ)) := by
      rw [← infraredCharacterMomentum_apply α hα y]
      change _ = f y * (τ y * χ ((QuotientAddGroup.mk' Γ) (-y)))
      simp only [map_neg, QuotientAddGroup.mk'_apply]
      ring
    simp_rw [he]
    exact hfourier _ (infraredCharacterMomentum_mem α)
  unfold infraredTorusImageCovariance
  rw [infraredTwistedPeriodization_fourier_inversion Γ _ hs]
  simp_rw [hcoef, infraredShiftedCharacter_planeWave Γ τ hτ]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ hχ
  ring

end TiltedIsing.Impl.RG
