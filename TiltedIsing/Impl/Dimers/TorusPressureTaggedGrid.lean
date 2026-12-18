-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureZeroControl
public import TiltedIsing.Impl.Dimers.TorusPressureQuadratureTwo
import Mathlib.Tactic

/-! # Centered tagged momentum grids

The actual uniform momentum grid for the logarithmic pressure sums. Tags
at offset 0 or 1/2 represent the periodic and antiperiodic seam choices,
up to the harmless change of phase when the side length is odd.
-/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Dimers

open RG

/-- Uniform centered momentum-grid point, for arbitrary cell offsets. -/
@[expose] noncomputable def pressureTaggedGrid (m : ℕ) (τ₁ τ₂ : ℝ) (i j : ℕ) : ℝ × ℝ :=
  (-Real.pi + 2 * Real.pi * (((i : ℝ) + τ₁) / m),
    -Real.pi + 2 * Real.pi * (((j : ℝ) + τ₂) / m))

theorem pressureTaggedGrid_mem_square (m : ℕ) (hm : 0 < m) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1)
    (i j : ℕ) (hi : i < m) (hj : j < m) :
    pressureTaggedGrid m τ₁ τ₂ i j ∈ momentumSquare := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcoord (a : ℕ) (ha : a < m) (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
      -Real.pi ≤ -Real.pi + 2 * Real.pi * (((a : ℝ) + τ) / m) ∧
        -Real.pi + 2 * Real.pi * (((a : ℝ) + τ) / m) ≤ Real.pi := by
    have haR : (a : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_iff.mpr ha
    have hfrac : 0 ≤ ((a : ℝ) + τ) / m ∧ ((a : ℝ) + τ) / m ≤ 1 := by
      constructor
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) hτ.1) hmR.le
      · apply (div_le_one hmR).mpr
        linarith [hτ.2]
    constructor <;> nlinarith [Real.pi_pos, hfrac.1, hfrac.2]
  exact ⟨hcoord i hi τ₁ hτ₁, hcoord j hj τ₂ hτ₂⟩

/-- Coarse reciprocal-distance estimate on a separated actual tagged grid.
The offset is unrestricted; it does not enter the bound. -/
theorem pressureTaggedGrid_reciprocalDistanceSum_le
    (m : ℕ) (hm : 0 < m) (τ₁ τ₂ : ℝ) (z : ℝ × ℝ) (c r : ℝ)
    (hc : 0 < c) (hr : 0 < r)
    (hsep : ∀ i < m, ∀ j < m, c / m ≤ momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z)) :
    ((m : ℝ) ^ 2)⁻¹ *
        (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
          (momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z))⁻¹) ≤
      (2 * r / (2 * Real.pi / m) + 1) / c + 1 / r := by
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  apply uniformGrid_reciprocalSum_le_of_separation m hm
    (-Real.pi + 2 * Real.pi * τ₁ / m) (2 * Real.pi / m) z.1 c r
    (by positivity) hc hr _ hsep
  intro i _ j _
  have hnorm : |(pressureTaggedGrid m τ₁ τ₂ i j - z).1| ≤
      momentumNorm (pressureTaggedGrid m τ₁ τ₂ i j - z) :=
    (norm_fst_le _).trans (momentumProductNorm_le _)
  have he : -Real.pi + 2 * Real.pi * τ₁ / m + (2 * Real.pi / m) * (i : ℝ) - z.1 =
      (pressureTaggedGrid m τ₁ τ₂ i j - z).1 := by
    dsimp [pressureTaggedGrid]
    ring
  rw [he]
  exact hnorm

/-- The normalized square integral equals the iterated interval integral. -/
theorem pressure_square_integral_eq_iterated (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ k in momentumSquare, f k ∂(volume.prod volume)) =
      ∫ x in -Real.pi..Real.pi, ∫ y in -Real.pi..Real.pi, f (x, y) := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hprod : Integrable f ((volume.restrict (Set.Icc (-Real.pi) Real.pi)).prod
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold momentumSquare
  rw [← Measure.prod_restrict, MeasureTheory.integral_prod f hprod]
  have hinner (x : ℝ) : (∫ y in Set.Icc (-Real.pi) Real.pi, f (x, y)) =
      ∫ y in -Real.pi..Real.pi, f (x, y) := by
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le hπ).symm
  simp_rw [hinner]
  rw [integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le hπ).symm

/-- Affine rescaling from the unit square gives the source normalization
`dk/(2π)^2` exactly, without a convention-dependent scalar. -/
theorem pressure_unitSquare_integral_eq_normalized (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      f (-Real.pi + 2 * Real.pi * u, -Real.pi + 2 * Real.pi * v)) =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) * ∫ k in momentumSquare, f k ∂(volume.prod volume) := by
  have hp : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hin (u : ℝ) : (∫ v in (0 : ℝ)..1,
      f (-Real.pi + 2 * Real.pi * u, -Real.pi + 2 * Real.pi * v)) =
      (2 * Real.pi)⁻¹ * ∫ y in -Real.pi..Real.pi, f (-Real.pi + 2 * Real.pi * u, y) := by
    simpa only [mul_zero, add_zero, mul_one, hend, smul_eq_mul] using
      intervalIntegral.integral_comp_add_mul
        (fun y => f (-Real.pi + 2 * Real.pi * u, y)) hp (-Real.pi)
        (a := (0 : ℝ)) (b := 1)
  simp_rw [hin]
  rw [intervalIntegral.integral_const_mul]
  have hout := intervalIntegral.integral_comp_add_mul
    (fun x => ∫ y in -Real.pi..Real.pi, f (x, y)) hp (-Real.pi) (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, add_zero, mul_one, hend, smul_eq_mul] at hout
  rw [hout, pressure_square_integral_eq_iterated f hf]
  ring

end TiltedIsing.Impl.Dimers
