-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryScaledOrders
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic

/-! # Summing the nonlinear ordinary receiving orders in the next field units -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem nonlinearEnvelope_sum {I : Type*} (e : I → ℝ≥0∞)
    (θ : ℝ≥0∞) (hsmall : θ * (∑' i, e i) ≤ (2 : ℝ≥0∞)⁻¹)
    (M : (n : ℕ) → (Fin (n+2) → I) → ℝ≥0∞)
    (hM : ∀ n p, M n p ≤ θ^(n+1) * ∏ k, e (p k)) :
    (∑' n, ∑' p, M n p) ≤ 2 * θ * (∑' i, e i)^2 := by
  let E := ∑' i, e i
  have horder (n : ℕ) : (∑' p, M n p) ≤ (θ * E^2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
    calc
      _ ≤ ∑' p, θ^(n+1) * ∏ k, e (p k) := ENNReal.tsum_le_tsum (hM n)
      _ = θ^(n+1) * E^(n+2) := by
        rw [ENNReal.tsum_mul_left, tsum_pi_product (fun _ : Fin (n+2) => e),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (θ * E^2) * (θ * E)^n := by
        rw [pow_succ θ, show n+2 = 2+n by omega, pow_add E, mul_pow]
        ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hsmall _)
  refine (ENNReal.tsum_le_tsum horder).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  ac_rfl

/-- At half the receiving radius, a positive even coefficient keeps its
own majorant after one field division. The factor four is the change in
the engineering area denominator. -/
theorem selectedOrdinary_mass_afterFieldDivision_le_of_envelope
    {m : ℕ} (T R κ a : ℝ) [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hT : 0 < T) (hR : 0 < R) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (d : ℂ)
    (ν : VectorMeasure ((Fin m ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hEven : 0 < m → ¬ Even m → ν = 0)
    (E : ℝ≥0∞)
    (hE : ENNReal.ofReal ((a * Real.sqrt (‖d‖/2))^m * (Real.sqrt R)^m) *
        (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ
          (fun l => R • x l) ∂ν.variation) ≤ E) :
    (if 0 < m then
      ENNReal.ofReal (a^m * (Real.sqrt (R/2))^m / (R/2)^2) *
        (∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*T) κ
          (fun l => (R/2) • x l) ∂((d^(m/2)) • ν).variation)
      else 0) ≤ ENNReal.ofReal (4/R^2) * E := by
  split_ifs with hm
  · by_cases he : Even m
    · exact (selectedOrdinary_weightedFieldDivision_le hm he T R κ a hT hR hκ ha d ν).trans
        (mul_le_mul' le_rfl hE)
    · simp [hEven hm he]
  · exact zero_le

/-- The period-independent nonlinear envelope from the signed connected
orders remains summable in the next engineering units. Keeping each
retained subset inside the envelope allows the same sequence to bound
every finite period. -/
theorem selectedOrdinary_nonlinearEnvelope_afterFieldDivision_le
    {I : Type*} (e : I → ℝ≥0∞) (θ : ℝ≥0∞)
    (hsmall : θ * (∑' i, e i) ≤ (2 : ℝ≥0∞)⁻¹)
    (R : ℝ) (hR : 0 < R)
    {K : (n : ℕ) → (Fin (n+2) → I) → Type*} [∀ n p, Fintype (K n p)]
    (E : ∀ n p, K n p → ℝ≥0∞)
    (hE : ∀ n p, (∑ k, E n p k) ≤ ENNReal.ofReal (R^2) * θ^(n+1) * ∏ k, e (p k)) :
    (∑' n, ∑' p, ∑ k, ENNReal.ofReal (4/R^2) * E n p k) ≤ 8 * θ * (∑' i, e i)^2 := by
  have hfactor : ENNReal.ofReal (4/R^2) * ENNReal.ofReal (R^2) = 4 := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
    norm_num
  have htuple n p : (∑ k, ENNReal.ofReal (4/R^2) * E n p k) ≤ 4 * (θ^(n+1) * ∏ k, e (p k)) := by
    calc
      _ = ENNReal.ofReal (4/R^2) * ∑ k, E n p k := by rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal (4/R^2) * (ENNReal.ofReal (R^2) * θ^(n+1) * ∏ k, e (p k)) :=
        mul_le_mul' le_rfl (hE n p)
      _ = (ENNReal.ofReal (4/R^2) * ENNReal.ofReal (R^2)) *
          (θ^(n+1) * ∏ k, e (p k)) := by ac_rfl
      _ = _ := by rw [hfactor]
  refine (ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (htuple n))).trans ?_
  have H := nonlinearEnvelope_sum e θ hsmall (fun n p => θ^(n+1) * ∏ k, e (p k))
    (fun _ _ => le_rfl)
  calc
    _ = 4 * (∑' n, ∑' p : Fin (n+2) → I, θ^(n+1) * ∏ k, e (p k)) := by
      simp only [ENNReal.tsum_mul_left]
    _ ≤ 4 * (2 * θ * (∑' i, e i)^2) := mul_le_mul' le_rfl H
    _ = _ := by rw [← mul_assoc, ← mul_assoc 4 2, show (4 : ℝ≥0∞)*2 = 8 by norm_num]

/-- The degree-weighted mass of the signed nonlinear output, in the next
field units, is at most eight times the branching constant times the
square of the incoming mass. Here `ν` is the family of retained
coefficients of arities `n+2` in
`selectedOrdinaryScaledOrders_of_weightedInput`. The hypothesis is its
word-tuple bound at the radius and degree weight before division.
The mass uses only positive degrees. -/
theorem selectedOrdinary_nonlinearMass_afterFieldDivision_le
    {I : Type*} (e : I → ℝ≥0∞) (θ : ℝ≥0∞)
    (hsmall : θ * (∑' i, e i) ≤ (2 : ℝ≥0∞)⁻¹)
    (T R κ a : ℝ) [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hT : 0 < T) (hR : 0 < R) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (d : ℂ)
    {K : (n : ℕ) → (Fin (n+2) → I) → Type*} [∀ n p, Fintype (K n p)]
    (m : ∀ n p, K n p → ℕ)
    (ν : ∀ n p k, VectorMeasure ((Fin (m n p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hEven : ∀ n p k, 0 < m n p k → ¬ Even (m n p k) → ν n p k = 0)
    (hM : ∀ n p, (∑ k, ENNReal.ofReal
      ((a * Real.sqrt (‖d‖/2))^(m n p k) * (Real.sqrt R)^(m n p k)) *
        (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ
          (fun l => R • x l) ∂(ν n p k).variation)) ≤
            ENNReal.ofReal (R^2) * θ^(n+1) * ∏ k, e (p k)) :
    (∑' n, ∑' p, ∑ k, if 0 < m n p k then
      ENNReal.ofReal (a^(m n p k) * (Real.sqrt (R/2))^(m n p k) / (R/2)^2) *
        (∫⁻ x, referenceUV_torusSteinerWeight ((R/2)*T) κ
          (fun l => (R/2) • x l) ∂((d^(m n p k/2)) • ν n p k).variation)
      else 0) ≤ 8 * θ * (∑' i, e i)^2 := by
  classical
  let F n p (k : K n p) := ENNReal.ofReal
    ((a * Real.sqrt (‖d‖/2))^(m n p k) * (Real.sqrt R)^(m n p k)) *
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ
      (fun l => R • x l) ∂(ν n p k).variation)
  exact (ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum fun p =>
    Finset.sum_le_sum fun k _ =>
      selectedOrdinary_mass_afterFieldDivision_le_of_envelope T R κ a hT hR hκ ha d
        (ν n p k) (hEven n p k) (F n p k) le_rfl)).trans
      (selectedOrdinary_nonlinearEnvelope_afterFieldDivision_le e θ hsmall R hR F hM)

end TiltedIsing.Impl.Reference.Packet7R1
