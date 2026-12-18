-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationPeriodicFourier
import Mathlib.Tactic

/-! # Two-dimensional periodic Fourier moments

The frequency-square integral is related explicitly to the source
normalized inverse transform. No whole-plane extension of a fast
multiplier is used.
-/

public section
open Classical MeasureTheory
namespace TiltedIsing.Impl.RG

/-- Unnormalized square Fourier integral, with the first coordinate
integrated on the inner interval. -/
@[expose] noncomputable def firstIntegrationSquareIntegral
    (f : ℝ → ℝ → ℂ) (m n : ℤ) : ℂ :=
  ∫ u in -Real.pi..Real.pi,
    (∫ t in -Real.pi..Real.pi, f t u*firstIntegrationPeriodicCharacter m t)*
      firstIntegrationPeriodicCharacter n u

/-- The source inverse transform is the normalized iterated square integral. -/
theorem firstIntegration_normalizedInverse_square (f : ℝ × ℝ → ℂ)
    (hf : ContinuousOn f momentumSquare) (x : ℤ × ℤ) :
    normalizedFourierInverse f x = (((2*Real.pi)^2 : ℝ)⁻¹) •
      firstIntegrationSquareIntegral (fun t u => f (t,u)) x.1 x.2 := by
  let F : ℝ × ℝ → ℂ := fun q => f q*Complex.exp
    (Complex.I*((q.1*(x.1 : ℝ)+q.2*(x.2 : ℝ) : ℝ) : ℂ))
  have hF : ContinuousOn F momentumSquare := hf.mul (by fun_prop)
  have hi : IntegrableOn F momentumSquare (volume.prod volume) :=
    ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hF
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have he (t u : ℝ) : F (t,u) =
      (f (t,u)*firstIntegrationPeriodicCharacter x.1 t)*firstIntegrationPeriodicCharacter x.2 u := by
    unfold F firstIntegrationPeriodicCharacter
    rw [mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hprod : (∫ q in momentumSquare, F q ∂(volume.prod volume)) =
      ∫ u in Set.Icc (-Real.pi) Real.pi, ∫ t in Set.Icc (-Real.pi) Real.pi, F (t,u) := by
    change (∫ q in Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi, F q ∂(volume.prod volume)) = _
    rw [← Measure.prod_restrict]
    exact integral_prod_symm F (by simpa only [Measure.prod_restrict,IntegrableOn,momentumSquare] using hi)
  unfold normalizedFourierInverse
  change (((2*Real.pi)^2 : ℝ)⁻¹) • ∫ q, momentumSquare.indicator F q ∂(volume.prod volume) = _
  have hm : MeasurableSet momentumSquare := measurableSet_Icc.prod measurableSet_Icc
  rw [integral_indicator hm,hprod]
  simp_rw [he,integral_mul_const,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hπ]
  rfl

/-- One coordinate's all-order moment estimate, with periodic endpoint
cancellation and bounds on the actual derivative tower. -/
theorem firstIntegrationSquareIntegral_moment (u : ℕ → ℝ → ℝ → ℂ)
    (hd : ∀ r z, z ∈ Set.Icc (-Real.pi) Real.pi →
      ∀ t, t ∈ Set.Icc (-Real.pi) Real.pi → HasDerivAt (fun t => u r t z) (u (r+1) t z) t)
    (hp : ∀ r z, z ∈ Set.Icc (-Real.pi) Real.pi → u r Real.pi z = u r (-Real.pi) z)
    (A B : ℝ) (hj : ∀ r z, z ∈ Set.Icc (-Real.pi) Real.pi →
      ∀ t, t ∈ Set.Icc (-Real.pi) Real.pi → ‖u r t z‖ ≤ A*B^r*(Nat.factorial r : ℝ)^2)
    (m n : ℤ) (r : ℕ) :
    |(m : ℝ)|^r*‖firstIntegrationSquareIntegral (u 0) m n‖ ≤
      (2*Real.pi)^2*A*B^r*(Nat.factorial r : ℝ)^2 := by
  let c : ℂ := (-(Complex.I*(m : ℂ)))^r
  have hc : ‖c‖ = |(m : ℝ)|^r := by simp [c,norm_mul,Complex.norm_intCast]
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -Real.pi) (b := Real.pi)
    (f := fun z => c*((∫ t in -Real.pi..Real.pi, u 0 t z*firstIntegrationPeriodicCharacter m t)*
      firstIntegrationPeriodicCharacter n z))
    (C := (2*Real.pi)*A*B^r*(Nat.factorial r : ℝ)^2) (by
      intro z hz
      have hzc : z ∈ Set.Icc (-Real.pi) Real.pi := by
        simpa only [Set.uIcc_of_le hπ] using Set.uIoc_subset_uIcc hz
      rw [norm_mul,norm_mul,hc,firstIntegrationPeriodicCharacter_norm,mul_one]
      exact firstIntegrationPeriodic_integral_moment (fun i t => u i t z)
        (fun i t ht => hd i z hzc t ht) (fun i => hp i z hzc)
        A B (fun i t ht => hj i z hzc t ht) m r)
  rw [intervalIntegral.integral_const_mul,norm_mul,hc] at hb
  have hab : |Real.pi-(-Real.pi)| = 2*Real.pi := by rw [abs_of_nonneg (by linarith [Real.pi_pos])]; ring
  rw [hab] at hb
  change |(m : ℝ)|^r*‖firstIntegrationSquareIntegral (u 0) m n‖ ≤ _ at hb
  exact hb.trans_eq (by ring)

end TiltedIsing.Impl.RG
