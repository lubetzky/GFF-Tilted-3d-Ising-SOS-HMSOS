-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuadraticTracePinned
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellBlockDifferenceDegrees
public import TiltedIsing.Impl.RG.ReferenceUVTorusNormalizedShell
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm

/-! # The quadratic cutoff difference in the joint UV norm -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- At one coupling order the quadratic cutoff difference, summed
over fermion colors, is controlled by the two-source quadratic
difference at the preceding order. The right side is the actual
`(q,f) = (2,2)` summand of the irrelevant norm. -/
theorem nativeUVC3TopQuadratic_differenceMass_succ_le
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ A : ℝ) (hκ : 0 ≤ κ) :
    let D := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ A
    D (r+1) 0 2 ≤ (2 * ENNReal.ofReal C) * D r 2 2 := by
  classical
  intro D
  let b : Fin 0 → Bool := Fin.elim0
  let χ : Fin 2 → Bool := fun i => Fin.addCases b (fun k : Fin 2 => decide (k = 0)) i
  let j : Fin 2 ⊕ Fin 0 := .inl 0
  let Q (α : Fin 2 → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂
      (nativeUVC3TopCoefficient L width hL hw top' h M' (r+1) b α j -
        nativeUVC3TopCoefficient L width hL hw top h M (r+1) b α j).variation
  let T (p : Fin 2 → Bool) (α : Fin 2 → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂
      (nativeUVC3TopCoefficient L width hL hw top' h M' r p α (.inl 0) -
        nativeUVC3TopCoefficient L width hL hw top h M r p α (.inl 0)).variation
  let c := 2 * ENNReal.ofReal C
  have hQ (α : Fin 2 → Bool × Bool) : Q α ≤ c * T χ α := by
    have H := nativeUVC3TopQuadratic_couplingDerivative_difference_norm_le
      r 2 L width hL hw hside top' top h M' M hh' hh C hC hbound κ hκ rfl j α
    change ((r+1 : ℕ) : ℝ≥0∞) * Q α ≤ c * T χ α at H
    have hnat : (1 : ℝ≥0∞) ≤ ((r+1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 1 ≤ r+1 by omega)
    exact (le_mul_of_one_le_left' hnat).trans H
  have h₂ : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ) := by decide
  unfold D nativeUVC3TopSteinerInputDifferenceMass
  simp only [dite_eq_left h₂]
  have hfun : ∀ p : Fin 0 → Bool, p = b := fun p => funext fun i => Fin.elim0 i
  simp only [hfun, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero,
    one_nsmul]
  change ENNReal.ofReal (A^2) * ∑ α, Q α ≤ c * (ENNReal.ofReal (A^2) * ∑ p, ∑ α, T p α)
  rw [mul_left_comm c]
  apply mul_le_mul' le_rfl
  calc
    _ ≤ ∑ α, c * T χ α := Finset.sum_le_sum fun α _ => hQ α
    _ = c * ∑ α, T χ α := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul' le_rfl
      (Finset.single_le_sum (f := fun p => ∑ α, T p α) (fun _ _ => zero_le) (Finset.mem_univ χ))

/-- The signed quadratic cutoff difference costs one coupling factor and
two source fugacities in the dimensionless norm. This estimate isolates
the quadratic term in the marginal cutoff recurrence of the proof of Lemma 5.49 [`lem:gaussian-uv-input`]. -/
theorem nativeUVC3TopQuadratic_differenceSeries_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ A : ℝ) (hκ : 0 ≤ κ) (γ ζ τ : ℝ≥0∞) :
    let D := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ A
    ζ^2 * (τ * ∑' r, γ^(r+1) * D (r+1) 0 2) ≤
      (2 * ENNReal.ofReal C * γ) * (τ * referenceUV_uvIrrelevantJointMass γ ζ D) := by
  classical
  intro D
  let c := 2 * ENNReal.ofReal C
  have hI : referenceUV_uvIrrelevantPair 2 2 := by decide
  calc
    _ = τ * ∑' r, ζ^2 * (γ^(r+1) * D (r+1) 0 2) := by
      simp only [ENNReal.tsum_mul_left, mul_left_comm (ζ^2) τ]
    _ ≤ τ * ∑' r, (c * γ) * (γ^r * ζ^2 * D r 2 2) := by
      apply mul_le_mul' le_rfl
      refine ENNReal.tsum_le_tsum fun r => ?_
      have H := nativeUVC3TopQuadratic_differenceMass_succ_le r L width hL hw hside
        top top' h M M' hh hh' C hC hbound κ A hκ
      change D (r+1) 0 2 ≤ c * D r 2 2 at H
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl H)).trans_eq ?_
      rw [pow_succ γ r]
      ac_rfl
    _ = (c * γ) * (τ * ∑' r, γ^r * ζ^2 * D r 2 2) := by
      rw [ENNReal.tsum_mul_left, mul_left_comm]
    _ ≤ _ := by
      apply mul_le_mul' le_rfl
      apply mul_le_mul' le_rfl
      unfold referenceUV_uvIrrelevantJointMass referenceUV_uvJointMass
      refine ENNReal.tsum_le_tsum fun r => ?_
      refine le_trans ?_ (ENNReal.le_tsum 2)
      refine le_trans ?_ (ENNReal.le_tsum 2)
      simp only [ite_eq_left hI, le_rfl]

/-- The entire dimensionless quadratic cutoff difference is paid by the
irrelevant difference with the factor `2 C γ / ζ²`. Its order-zero
coefficient vanishes at both cutoffs. -/
theorem nativeUVC3TopQuadratic_normalizedDifference_le
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (γ : ℝ≥0∞) :
    let ζ := referenceUV_sourceFugacity ρ h
    let τ := referenceUV_uvNormScale h
    let D := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ
      (referenceUV_fermionFugacity ε h)
    τ * (∑' r, γ^r * D r 0 2) ≤
      ((ζ^2)⁻¹ * (2 * ENNReal.ofReal C * γ)) *
        (τ * referenceUV_uvIrrelevantJointMass γ ζ D) := by
  intro ζ τ D
  have hzero : D 0 0 2 = 0 := by
    unfold D nativeUVC3TopSteinerInputDifferenceMass
    simp only [dite_eq_left (by decide : 2 ≤ (2 : ℕ) ∧ Even (2 : ℕ)),
      nativeUVC3TopCoefficient_zeroCouplingOrder_at_zeroSources,
      sub_self, VectorMeasure.variation_zero, lintegral_zero_measure,
      Finset.sum_const_zero, mul_zero]
  have hζ : ζ ≠ 0 := by
    change ENNReal.ofReal (ρ * (2 : ℝ)^(h : ℤ)) ≠ 0
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hζt : ζ ≠ ⊤ := ENNReal.ofReal_ne_top
  have H := nativeUVC3TopQuadratic_differenceSeries_le L width hL hw hside top top' h M M'
    hh hh' C hC hbound κ (referenceUV_fermionFugacity ε h) hκ γ ζ τ
  change ζ^2 * (τ * ∑' r, γ^(r+1) * D (r+1) 0 2) ≤
    (2 * ENNReal.ofReal C * γ) * (τ * referenceUV_uvIrrelevantJointMass γ ζ D) at H
  have H' := mul_le_mul' (le_refl ((ζ^2)⁻¹)) H
  rw [← mul_assoc, ENNReal.inv_mul_cancel (pow_ne_zero _ hζ) (ENNReal.pow_ne_top hζt), one_mul,
    ← mul_assoc] at H'
  rw [tsum_eq_zero_add' ENNReal.summable, hzero, mul_zero, zero_add]
  exact H'

end TiltedIsing.Impl.Reference
