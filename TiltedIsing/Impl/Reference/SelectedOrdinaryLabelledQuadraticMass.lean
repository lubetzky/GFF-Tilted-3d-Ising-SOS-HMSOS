-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryQuadraticJet
import all TiltedIsing.Impl.Reference.SelectedOrdinaryQuadraticJet
import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetMass
import Mathlib.Tactic

/-! # Displacement estimates for both orders of the native quadratic trim -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem displacement_pow_le_exp {κ d : ℝ} (hκ : 0 < κ)
    (hd : 0 ≤ d) (p : ℕ) :
    d^p ≤ ((2*p).factorial : ℝ) / (κ/2)^(2*p) * Real.exp ((κ/2) * Real.sqrt d) := by
  have h := Real.pow_div_factorial_le_exp (x := (κ/2) * Real.sqrt d) (by positivity) (2*p)
  rw [mul_pow, pow_mul (Real.sqrt d), Real.sq_sqrt hd] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos (half_pos hκ) _)).mpr
  rw [mul_comm (d^p)]
  simpa only [mul_comm (Real.exp ((κ/2) * Real.sqrt d))] using
    (div_le_iff₀ (by positivity : (0 : ℝ) < ((2*p).factorial : ℝ))).mp h

/-- A quadratic Taylor coefficient can spend one or two displacement
factors from the incoming spatial weight in incoming shell units.
Taking `p = 1`, `k = 0` covers a quadratic with one incoming
derivative. Taking `p = 2`, `k = 1` covers a bare quadratic. -/
theorem selectedOrdinaryQuadraticJet_scaled_moment_le
    {I : Type*} [Fintype I] [Nonempty I] (T κ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] (hr : 0 < r) (hκ : 0 < κ)
    (a b : I) (μ : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (k p : ℕ) (m : (I → ℝ × ℝ) → ℝ) (hm : Measurable m) :
    let u (x : I → ℝ × ℝ) := referenceUV_squareCellLift T
      (referenceUV_toSquareTorus T (x a) - referenceUV_toSquareTorus T (x b))
    let ν := referencePlanar_p115_taylorJetMeasure k μ u m
    (∀ x, ‖m x‖ ≤ ‖u x‖^p) →
    (∫⁻ y, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ ((r/2) • y) 0) ∂ν.variation) ≤
      ENNReal.ofReal (r⁻¹^p * (((2*p).factorial : ℝ) / (κ/2)^(2*p))) *
        ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂μ.variation := by
  classical
  intro u ν hMoment
  let W (y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ ((r/2) • y) 0)
  let C : ℝ := r⁻¹^p * (((2*p).factorial : ℝ) / (κ/2)^(2*p))
  have hu : Measurable u :=
    (referenceUV_squareCellLift_measurable T).comp
      (((referenceUV_toSquareTorus_measurable T).comp (measurable_pi_apply a)).sub
        ((referenceUV_toSquareTorus_measurable T).comp (measurable_pi_apply b)))
  have hW (y : ℝ × ℝ) :
      W y = ENNReal.ofReal ((1 + r*‖y‖/2)^2 * Real.exp (2*κ*Real.sqrt (r*‖y‖/2))) := by
    simp [W, referenceUV_steinerEdgeWeight, norm_smul, Real.norm_of_nonneg (half_pos hr).le,
      div_mul_eq_mul_div]
  have hmono (x : I → ℝ × ℝ) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : W (t • u x) ≤ W (u x) := by
    have hd : ‖t • u x‖ ≤ ‖u x‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    rw [hW, hW]
    apply ENNReal.ofReal_le_ofReal
    gcongr
  refine (referencePlanar_p115_taylorJetMeasure_weightedVariation_le k μ u hu m hm W (by
    have hCont : Continuous fun y : ℝ × ℝ =>
        (1 + r*‖y‖/2)^2 * Real.exp (2*κ*Real.sqrt (r*‖y‖/2)) := by fun_prop
    rw [show W = _ from funext hW]
    exact hCont.measurable.ennreal_ofReal) hmono).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  let d := ‖r • u x‖
  let q l := referenceUV_toSquareTorus (r*T) (r • x l)
  have hda : d = dist (q a) (q b) := by
    have hScale (y : ℝ × ℝ) :
        ‖referenceUV_toSquareTorus (r*T) (r • y)‖ =
          r * ‖referenceUV_toSquareTorus T y‖ := by
      simp only [referenceUV_toSquareTorus, Prod.norm_def, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, AddCircle.norm_coe_mul, abs_of_pos hr, mul_max_of_nonneg _ _ hr.le]
    rw [dist_eq_norm]
    have hsub (S : ℝ) (y z : ℝ × ℝ) :
        referenceUV_toSquareTorus S y - referenceUV_toSquareTorus S z =
          referenceUV_toSquareTorus S (y-z) :=
      Prod.ext (AddCircle.coe_sub S y.1 z.1).symm (AddCircle.coe_sub S y.2 z.2).symm
    rw [show q a - q b = referenceUV_toSquareTorus (r*T) (r • (x a-x b)) by
      rw [smul_sub]
      exact hsub .., hScale, ← hsub]
    unfold d u
    rw [norm_smul, Real.norm_of_nonneg hr.le, referenceUV_squareCellLift_norm T Fact.out]
  have hEdge : ENNReal.ofReal ((1+d)^2 * Real.exp (2*κ*Real.sqrt d)) ≤
      referenceUV_torusSteinerWeight (r*T) κ (r • x) := by
    rw [hda]
    exact edgeWeight_le_torusSteiner (r*T) κ hκ.le (r • x) a b
  have hrad : r * ‖u x‖ = d := by simp [d, norm_smul, Real.norm_of_nonneg hr.le]
  have hsqrt : Real.sqrt (d/2) ≤ (3/4)*Real.sqrt d := by
    have h : d/2 ≤ ((3/4)*Real.sqrt d)^2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      linarith only [show 0 ≤ d from norm_nonneg _]
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))
  have hexp : (κ/2)*Real.sqrt d + 2*κ*Real.sqrt (d/2) ≤ 2*κ*Real.sqrt d := by
    linarith only [mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 2*κ by positivity)]
  have hMoment' : ‖m x‖ ≤ r⁻¹^p * d^p := by
    calc
      _ ≤ ‖u x‖^p := hMoment x
      _ = _ := by
        rw [← mul_pow, ← hrad, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
  have hPay : ‖m x‖ ≤ C * Real.exp ((κ/2) * Real.sqrt d) := by
    exact hMoment'.trans (by
      dsimp only [C]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (displacement_pow_le_exp hκ (norm_nonneg _) p)
        (by positivity))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  change ‖m x‖ₑ * W (u x) ≤ ENNReal.ofReal C * referenceUV_torusSteinerWeight (r*T) κ (r • x)
  rw [hW, hrad, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine le_trans ?_ (mul_le_mul' (a := ENNReal.ofReal C) le_rfl hEdge)
  rw [← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (C * Real.exp ((κ/2)*Real.sqrt d)) *
        ((1+d/2)^2 * Real.exp (2*κ*Real.sqrt (d/2))) :=
      mul_le_mul_of_nonneg_right hPay
        (by positivity)
    _ = C * ((1+d/2)^2 * Real.exp ((κ/2)*Real.sqrt d + 2*κ*Real.sqrt (d/2))) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_mul (pow_le_pow_left₀ (by positivity)
        (by linarith only [show 0 ≤ d from norm_nonneg _]) _) (Real.exp_le_exp.mpr hexp)
        (Real.exp_nonneg _) (by positivity)

/-- A quadratic Taylor coefficient can spend one or two displacement
factors from the incoming spatial weight in incoming shell units.
Taking `p = 1`, `k = 0` covers a quadratic with one incoming
derivative. Taking `p = 2`, `k = 1` covers a bare quadratic. -/
theorem selectedOrdinaryQuadraticJet_halfRadius_moment_le
    {I : Type*} [Fintype I] [Nonempty I] (T κ : ℝ) [Fact (0 < T)] (hκ : 0 < κ)
    (a b : I) (μ : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (k p : ℕ) (m : (I → ℝ × ℝ) → ℝ) (hm : Measurable m) :
    let u (x : I → ℝ × ℝ) := referenceUV_squareCellLift T
      (referenceUV_toSquareTorus T (x a) - referenceUV_toSquareTorus T (x b))
    let ν := referencePlanar_p115_taylorJetMeasure k μ u m
    (∀ x, ‖m x‖ ≤ ‖u x‖^p) →
    (∫⁻ y, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ ((1/2 : ℝ) • y) 0) ∂ν.variation) ≤
      ENNReal.ofReal (((2*p).factorial : ℝ) / (κ/2)^(2*p)) *
        ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  intro u ν hMoment
  let : Fact (0 < 1 * T) := ⟨by simpa using (Fact.out : 0 < T)⟩
  simpa only [inv_one, one_pow, one_mul, one_smul] using
    selectedOrdinaryQuadraticJet_scaled_moment_le T κ 1 (by norm_num) hκ a b μ k p m hm (by simpa only [one_smul] using hMoment)

end TiltedIsing.Impl.Reference.Packet7R1
