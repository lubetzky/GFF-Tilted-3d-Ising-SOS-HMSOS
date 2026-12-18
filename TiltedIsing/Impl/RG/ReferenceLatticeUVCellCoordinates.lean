-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVComplexCell
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Coordinates on the physical period cell -/

public section
namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- The standard period cell is the half-open unit square. -/
theorem referenceLattice_standard_cell :
    ZSpan.fundamentalDomain (Module.Basis.finTwoProd ℝ) =
      Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  ext x
  simp only [ZSpan.mem_fundamentalDomain, Set.mem_prod, Set.mem_Ico,
    Module.Basis.coe_finTwoProd_repr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_zero]
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h₀, h₁⟩ i
    fin_cases i <;> assumption

/-- Applying the period matrix maps the unit square bijectively to its period cell. -/
theorem referenceLattice_period_cell_image
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) :
    referenceLatticeMatrixApply B '' (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) =
      ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB) := by
  rw [← referenceLattice_standard_cell]
  exact ZSpan.map_fundamentalDomain (Module.Basis.finTwoProd ℝ)
    (referenceLatticeMatrixContinuousLinearEquiv B hB).toLinearEquiv

/-- Integration over a period cell in unit-square coordinates. -/
theorem referenceLattice_period_cell_integral
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (f : (ℝ × ℝ) → ℂ) :
    (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB), f x) =
      (referenceLatticeVolume B : ℂ) *
        ∫ u in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
          f (referenceLatticeMatrixApply B u) := by
  classical
  let D : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
  let E := referenceLatticeMatrixContinuousLinearEquiv B hB
  have hm : MeasurableSet D := measurableSet_Ico.prod measurableSet_Ico
  have hc : ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB) = E '' D := by
    exact (referenceLattice_period_cell_image B hB).symm
  have hcomp : (fun u => (E '' D).indicator f (E u)) =
      D.indicator (fun u => f (E u)) := by
    funext u
    rw [Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_image, E.injective.eq_iff, exists_eq_right]
  have hi := referenceLatticeMatrixApply_integral B hB ((E '' D).indicator f)
  change (∫ u, (E '' D).indicator f (E u)) = _ at hi
  rw [hcomp, integral_indicator hm] at hi
  have hme : MeasurableSet (E '' D) := E.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hm
  rw [integral_indicator hme] at hi
  rw [hc]
  have hv : (B.det : ℝ) ≠ 0 := hB
  have habs : |B.det⁻¹| * |B.det| = 1 := by rw [abs_inv, inv_mul_cancel₀ (abs_ne_zero.mpr hv)]
  have hcabs : ((|B.det⁻¹| : ℝ) : ℂ) * ((|B.det| : ℝ) : ℂ) = 1 := by exact_mod_cast habs
  have hi' : (∫ u in D, f (E u)) =
      ((|B.det⁻¹| : ℝ) : ℂ) * ∫ x in E '' D, f x := by simpa [smul_eq_mul] using hi
  change (∫ x in E '' D, f x) = (referenceLatticeVolume B : ℂ) * ∫ u in D, f (E u)
  rw [hi']
  simp only [referenceLatticeVolume]
  calc
    _ = (((|B.det⁻¹| : ℝ) : ℂ) * ((|B.det| : ℝ) : ℂ)) *
        (∫ x in E '' D, f x) := by rw [hcabs, one_mul]
    _ = _ := by ring

/-- A nontrivial integer Fourier mode has zero mean on the unit interval. -/
theorem referenceLattice_unitInterval_character_integral (n : ℤ) (hn : n ≠ 0) :
    (∫ t in Set.Ico (0 : ℝ) 1,
      Complex.exp (((n : ℂ) * (2 * Real.pi * Complex.I)) * t)) = 0 := by
  have hc : (n : ℂ) * (2 * Real.pi * Complex.I) ≠ 0 := by
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero hn' (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)
  have hi := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hc
  have he : Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I n
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, he, sub_self,
    zero_div] at hi
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hi
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc]
  exact hi

/-- The mean of an integer character on the unit interval. -/
theorem referenceLattice_unitInterval_character (n : ℤ) :
    (∫ t in Set.Ico (0 : ℝ) 1,
      Complex.exp (((n : ℂ) * (2 * Real.pi * Complex.I)) * t)) =
      if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · subst n
    simp
  · simp [h, referenceLattice_unitInterval_character_integral n h]

/-- Integer characters are orthogonal on the half-open unit square. -/
theorem referenceLattice_unitSquare_character (m n : ℤ) :
    (∫ u in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
      Complex.exp (((m : ℂ) * (2 * Real.pi * Complex.I)) * u.1 +
        ((n : ℂ) * (2 * Real.pi * Complex.I)) * u.2)) =
      if m = 0 ∧ n = 0 then 1 else 0 := by
  simp_rw [Complex.exp_add]
  rw [Measure.volume_eq_prod]
  rw [MeasureTheory.setIntegral_prod_mul
    (fun t : ℝ => Complex.exp (((m : ℂ) * (2 * Real.pi * Complex.I)) * t))
    (fun t : ℝ => Complex.exp (((n : ℂ) * (2 * Real.pi * Complex.I)) * t))]
  rw [referenceLattice_unitInterval_character, referenceLattice_unitInterval_character]
  split_ifs <;> simp_all

/-- In period coordinates the two antiperiodic phases have an integer frequency. -/
theorem referenceLattice_mode_pairing_period_coordinates
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (k l : ℤ × ℤ) (u : ℝ × ℝ) :
    momentumPairing (referenceLatticeModeMomentum B k) (referenceLatticeMatrixApply B u) +
      momentumPairing (referenceLatticeModeMomentum B l) (referenceLatticeMatrixApply B u) =
    2 * Real.pi * (((k.1 + l.1 + 1 : ℤ) : ℝ) * u.1 +
      ((k.2 + l.2 + 1 : ℤ) : ℝ) * u.2) := by
  have hk := referenceLatticeMatrixApply_dual_pairing B hB (referenceDensityModeCoordinate k) u
  have hl := referenceLatticeMatrixApply_dual_pairing B hB (referenceDensityModeCoordinate l) u
  simp only [referenceLatticeModeMomentum, momentumPairing, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] 
  push_cast
  dsimp [referenceDensityModeCoordinate] at hk hl ⊢
  linear_combination (2 * Real.pi) * hk + (2 * Real.pi) * hl

/-- Products of antiperiodic Fourier phases are orthogonal over a period cell. -/
theorem referenceLattice_period_cell_phase_orthogonality
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (k l : ℤ × ℤ) :
    (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) x : ℝ)) *
      Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B l) x : ℝ))) =
    if k.1 + l.1 + 1 = 0 ∧ k.2 + l.2 + 1 = 0 then
      (referenceLatticeVolume B : ℂ) else 0 := by
  rw [referenceLattice_period_cell_integral B hB]
  have heq (u : ℝ × ℝ) :
      Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k)
          (referenceLatticeMatrixApply B u) : ℝ)) *
      Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B l)
          (referenceLatticeMatrixApply B u) : ℝ)) =
      Complex.exp ((((-(k.1 + l.1 + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * u.1 +
        (((-(k.2 + l.2 + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * u.2) := by
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add,
      referenceLattice_mode_pairing_period_coordinates B hB]
    congr 1
    push_cast
    ring
  simp_rw [heq, referenceLattice_unitSquare_character]
  split_ifs with h₁ h₂ <;> simp_all <;> omega

end TiltedIsing.Impl.RG
