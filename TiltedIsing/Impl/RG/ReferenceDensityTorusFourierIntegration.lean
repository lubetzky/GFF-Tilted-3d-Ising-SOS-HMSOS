-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBaseChart
public import TiltedIsing.Impl.RG.ReferenceDensityTorusSetup
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

/-! # Fourier readout of the unnormalized spatial Haar integral -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

/-- The periodic character of a density transfer on the square torus. -/
@[expose] noncomputable def referenceDensityTorusCharacter (L : ℝ)
    (p : ℤ × ℤ) (z : ReferenceUVSquareTorus L) : ℂ :=
  @fourier L (-p.1) z.1 * @fourier L (-p.2) z.2

/-- On real lifts, the torus character is exactly the phase of a density insertion. -/
theorem referenceDensityTorusCharacter_onLift (L : ℝ) (p : ℤ × ℤ) (x : ℝ × ℝ) :
    referenceDensityTorusCharacter L p (referenceUV_toSquareTorus L x) =
      referenceDensityTorusDifferencePhase L x p := by
  unfold referenceDensityTorusCharacter referenceUV_toSquareTorus referenceDensityTorusDifferencePhase
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Transfer characters multiply by adding their integer labels. -/
theorem referenceDensityTorusCharacter_mul (L : ℝ) (p q : ℤ × ℤ)
    (z : ReferenceUVSquareTorus L) :
    referenceDensityTorusCharacter L p z * referenceDensityTorusCharacter L q z =
      referenceDensityTorusCharacter L (p + q) z := by
  simp only [referenceDensityTorusCharacter, Prod.fst_add, Prod.snd_add, neg_add, fourier_add]
  ring

/-- A position shift multiplies the character by its value on the shift. -/
theorem referenceDensityTorusCharacter_add (L : ℝ) (p : ℤ × ℤ)
    (x y : ReferenceUVSquareTorus L) :
    referenceDensityTorusCharacter L p (x + y) =
      referenceDensityTorusCharacter L p x * referenceDensityTorusCharacter L p y := by
  simp only [referenceDensityTorusCharacter, Prod.fst_add, Prod.snd_add, fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  ring

/-- Every torus character is continuous, including at the cell seam. -/
theorem referenceDensityTorusCharacter_continuous (L : ℝ) (p : ℤ × ℤ) :
    Continuous (referenceDensityTorusCharacter L p) :=
  ((@fourier L (-p.1)).continuous.comp continuous_fst).mul
    ((@fourier L (-p.2)).continuous.comp continuous_snd)

private theorem integral_circleCharacter (L : ℝ) [Fact (0 < L)] (n : ℤ) :
    (∫ x : AddCircle L, @fourier L n x) = if n = 0 then (L : ℂ) else 0 := by
  have hL : 0 < L := Fact.out
  by_cases hn : n = 0
  · simp [hn, Measure.real, AddCircle.measure_univ, hL.le]
  · rw [ite_eq_right hn]
    exact integral_eq_zero_of_add_right_eq_neg (μ := (volume : Measure (AddCircle L)))
      (fourier_add_half_inv_index hn hL)

/-- The Haar integral of a density transfer is the torus area at zero
transfer and vanishes at every other integer frequency. -/
theorem referenceDensityTorusCharacter_integral (L : ℝ) [Fact (0 < L)] (p : ℤ × ℤ) :
    (∫ z, referenceDensityTorusCharacter L p z) =
      if p = 0 then (L : ℂ)^2 else 0 := by
  change (∫ z : AddCircle L × AddCircle L, @fourier L (-p.1) z.1 * @fourier L (-p.2) z.2
    ∂(volume.prod volume)) = _
  rw [integral_prod_mul, integral_circleCharacter, integral_circleCharacter]
  have hp : p = 0 ↔ p.1 = 0 ∧ p.2 = 0 :=
    ⟨fun h => by simp [h], fun ⟨h₁,h₂⟩ => Prod.ext h₁ h₂⟩
  simp only [hp, neg_eq_zero]
  by_cases h₁ : p.1 = 0 <;> by_cases h₂ : p.2 = 0 <;> simp [h₁, h₂, pow_two]

/-- The potential pairing contributes one factor of the torus area and
conserves transfer. The Fourier transform takes the transfer of the first density. -/
theorem referenceDensityTorusCharacter_interaction_integral
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (p q : ℤ × ℤ) :
    (∫ xy : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L,
      v (xy.1 - xy.2) * referenceDensityTorusCharacter L p xy.1 *
        referenceDensityTorusCharacter L q xy.2) =
      (if p + q = 0 then (L : ℂ)^2 else 0) *
        ∫ z, v z * referenceDensityTorusCharacter L p z := by
  have hc := referenceDensityTorusCharacter_continuous L
  have hI : Integrable (fun xy : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L =>
    v (xy.1 - xy.2) * referenceDensityTorusCharacter L p xy.1 *
          referenceDensityTorusCharacter L q xy.2) (volume.prod volume) :=
    (((hv.comp (continuous_fst.sub continuous_snd)).mul ((hc p).comp continuous_fst)).mul
      ((hc q).comp continuous_snd)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ xy, _ ∂(volume.prod volume)) = _
  rw [integral_prod_symm _ hI]
  have hinner (y : ReferenceUVSquareTorus L) :
      (∫ x : ReferenceUVSquareTorus L, v (x - y) * referenceDensityTorusCharacter L p x *
        referenceDensityTorusCharacter L q y) =
        referenceDensityTorusCharacter L (p + q) y *
          ∫ z, v z * referenceDensityTorusCharacter L p z := by
    let F := fun x => v (x - y) * referenceDensityTorusCharacter L p x *
      referenceDensityTorusCharacter L q y
    letI : (volume : Measure (ReferenceUVSquareTorus L)).IsAddRightInvariant := by
      change ((volume : Measure (AddCircle L)).prod (volume : Measure (AddCircle L))).IsAddRightInvariant
      infer_instance
    change (∫ x, F x) = _
    rw [← integral_add_right_eq_self (μ := (volume : Measure (ReferenceUVSquareTorus L))) F y]
    have he (x : ReferenceUVSquareTorus L) :
        F (x + y) = referenceDensityTorusCharacter L (p + q) y *
          (v x * referenceDensityTorusCharacter L p x) := by
      dsimp only [F]
      rw [add_sub_cancel_right, referenceDensityTorusCharacter_add, ← referenceDensityTorusCharacter_mul]
      ring
    simp_rw [he, integral_const_mul]
  simp_rw [hinner]
  rw [integral_mul_const, referenceDensityTorusCharacter_integral]

end TiltedIsing.Impl.RG
