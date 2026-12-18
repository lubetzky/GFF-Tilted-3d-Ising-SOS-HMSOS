-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFastSymbolJets
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Periodic integration by parts for the fast Fourier kernel

Unlike a compactly supported whole-plane symbol, the fast multiplier is
nonzero on the boundary of the momentum square. Its Fourier estimate
therefore uses periodic boundary cancellation, §5.3 [`sec:first-integration`].
-/

public section
open Classical MeasureTheory
namespace TiltedIsing.Impl.RG

/-- Integer-frequency character in one source momentum coordinate. -/
@[expose] noncomputable def firstIntegrationPeriodicCharacter (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I*(m : ℂ)*(t : ℂ))

theorem firstIntegrationPeriodicCharacter_hasDerivAt (m : ℤ) (t : ℝ) :
    HasDerivAt (firstIntegrationPeriodicCharacter m)
      ((Complex.I*(m : ℂ))*firstIntegrationPeriodicCharacter m t) t := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I*(m : ℂ))).cexp
  change HasDerivAt (fun t : ℝ => Complex.exp (Complex.I*(m : ℂ)*(t : ℂ)))
    ((Complex.I*(m : ℂ))*Complex.exp (Complex.I*(m : ℂ)*(t : ℂ))) t
  convert h using 1 <;> simp [mul_comm]

theorem firstIntegrationPeriodicCharacter_norm (m : ℤ) (t : ℝ) :
    ‖firstIntegrationPeriodicCharacter m t‖ = 1 := by
  rw [firstIntegrationPeriodicCharacter,Complex.norm_exp]
  simp

/-- The characters agree at opposite ends of the momentum interval. -/
theorem firstIntegrationPeriodicCharacter_endpoints (m : ℤ) :
    firstIntegrationPeriodicCharacter m Real.pi =
      firstIntegrationPeriodicCharacter m (-Real.pi) := by
  have hp : firstIntegrationPeriodicCharacter m Real.pi = (-1 : ℂ)^m := by
    rw [firstIntegrationPeriodicCharacter,
      show Complex.I*(m : ℂ)*(Real.pi : ℂ) = (m : ℂ)*(Real.pi*Complex.I) by ring,
      Complex.exp_int_mul,Complex.exp_pi_mul_I]
  have hm : firstIntegrationPeriodicCharacter m (-Real.pi) = (-1 : ℂ)^m := by
    rw [firstIntegrationPeriodicCharacter,
      show Complex.I*(m : ℂ)*((-Real.pi : ℝ) : ℂ) = (m : ℂ)*(-(Real.pi*Complex.I)) by push_cast; ring,
      Complex.exp_int_mul,Complex.exp_neg_pi_mul_I]
  exact hp.trans hm.symm

/-- One integration by parts, with the endpoint term proved to vanish. -/
theorem firstIntegrationPeriodic_integral_derivative
    (u u' : ℝ → ℂ) (hu : ContinuousOn u (Set.Icc (-Real.pi) Real.pi))
    (hu' : ContinuousOn u' (Set.Icc (-Real.pi) Real.pi))
    (hd : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, HasDerivAt u (u' t) t)
    (hp : u Real.pi = u (-Real.pi)) (m : ℤ) :
    (∫ t in -Real.pi..Real.pi, u' t*firstIntegrationPeriodicCharacter m t) =
      -(Complex.I*(m : ℂ))*(∫ t in -Real.pi..Real.pi, u t*firstIntegrationPeriodicCharacter m t) := by
  have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hE : Continuous (firstIntegrationPeriodicCharacter m) :=
    continuous_iff_continuousAt.mpr (fun t =>
      (firstIntegrationPeriodicCharacter_hasDerivAt m t).continuousAt)
  have hE' : Continuous (fun t => (Complex.I*(m : ℂ))*firstIntegrationPeriodicCharacter m t) :=
    continuous_const.mul hE
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -Real.pi) (b := Real.pi) (u := u) (u' := u') (v := firstIntegrationPeriodicCharacter m)
    (v' := fun t => (Complex.I*(m : ℂ))*firstIntegrationPeriodicCharacter m t)
    (by simpa [Set.uIcc_of_le hπ] using hu)
    hE.continuousOn
    (fun t ht => hd t (by simpa [min_eq_left hπ,max_eq_right hπ] using Set.Ioo_subset_Icc_self ht))
    (fun t _ => firstIntegrationPeriodicCharacter_hasDerivAt m t)
    (ContinuousOn.intervalIntegrable (by simpa [Set.uIcc_of_le hπ] using hu'))
    (hE'.intervalIntegrable _ _)
  rw [hp,firstIntegrationPeriodicCharacter_endpoints,sub_self,zero_sub] at hb
  have he : (fun t => u t*((Complex.I*(m : ℂ))*firstIntegrationPeriodicCharacter m t)) =
      fun t => (Complex.I*(m : ℂ))*(u t*firstIntegrationPeriodicCharacter m t) := by
    funext t
    ring
  rw [he,intervalIntegral.integral_const_mul] at hb
  linear_combination hb

/-- Repeated periodic integration by parts for an actual derivative tower. -/
theorem firstIntegrationPeriodic_integral_jet (u : ℕ → ℝ → ℂ)
    (hd : ∀ n t, t ∈ Set.Icc (-Real.pi) Real.pi → HasDerivAt (u n) (u (n+1) t) t)
    (hp : ∀ n, u n Real.pi = u n (-Real.pi)) (m : ℤ) (n : ℕ) :
    (∫ t in -Real.pi..Real.pi, u n t*firstIntegrationPeriodicCharacter m t) =
      (-(Complex.I*(m : ℂ)))^n*(∫ t in -Real.pi..Real.pi, u 0 t*firstIntegrationPeriodicCharacter m t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [firstIntegrationPeriodic_integral_derivative (u n) (u (n+1))
      (fun t ht => (hd n t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd (n+1) t ht).continuousAt.continuousWithinAt)
      (hd n) (hp n) m,ih,pow_succ]
    ring

/-- The all-order Fourier moment estimate on one periodic coordinate. -/
theorem firstIntegrationPeriodic_integral_moment (u : ℕ → ℝ → ℂ)
    (hd : ∀ n t, t ∈ Set.Icc (-Real.pi) Real.pi → HasDerivAt (u n) (u (n+1) t) t)
    (hp : ∀ n, u n Real.pi = u n (-Real.pi))
    (A B : ℝ) (hj : ∀ n t, t ∈ Set.Icc (-Real.pi) Real.pi →
      ‖u n t‖ ≤ A*B^n*(Nat.factorial n : ℝ)^2) (m : ℤ) (n : ℕ) :
    |(m : ℝ)|^n*‖∫ t in -Real.pi..Real.pi, u 0 t*firstIntegrationPeriodicCharacter m t‖ ≤
      (2*Real.pi)*A*B^n*(Nat.factorial n : ℝ)^2 := by
  have he := congrArg norm (firstIntegrationPeriodic_integral_jet u hd hp m n)
  have hn : ‖-(Complex.I*(m : ℂ))‖ = |(m : ℝ)| := by
    simp only [norm_neg,norm_mul,Complex.norm_I,one_mul]
    exact_mod_cast (Complex.norm_intCast m)
  rw [norm_mul,norm_pow,hn] at he
  rw [← he]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := Real.pi)
    (f := fun t => u n t*firstIntegrationPeriodicCharacter m t)
    (C := A*B^n*(Nat.factorial n : ℝ)^2) (by
      intro t ht
      rw [norm_mul,firstIntegrationPeriodicCharacter_norm,mul_one]
      exact hj n t (by simpa [Set.uIcc_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])] using Set.uIoc_subset_uIcc ht))
  have hπ : 0 ≤ Real.pi-(-Real.pi) := by linarith [Real.pi_pos]
  rw [abs_of_nonneg hπ] at hb
  nlinarith [hb]

end TiltedIsing.Impl.RG
