-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticProductMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopOneSourceOrder
public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellBlockDifferenceDegrees
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementNorm
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import Mathlib.Tactic

/-! # Coupling series of the transported signed quartic difference -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The signed quartic difference, in the same scale norm as the
irrelevant trace, is linear in the trace and in the changed marked
quadratic. Both unperturbed marked factors are taken on their own band. -/
theorem nativeUVC3TopQuartic_normalizedDifference_le_of_markedMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (γ A A' B : ℝ≥0∞) :
    let v := nativeUVTorusPotential L width hL hw
    let e := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))
    let a (t : NativeUVC3TopDilation) (n r : ℕ) := ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
      nativeUVC3TopOneSourceMass L κ (nativeUVC3TopCoefficient L width hL hw t h n r χ α (.inr 0))
    let d := nativeUVC3TopOneSourceDifferenceOrderMass L width hL hw top top' h M M' κ
    let τ := referenceUV_uvNormScale h
    let ζ := referenceUV_sourceFugacity ρ h
    let F := referenceUV_fermionFugacity ε h
    let D := nativeUVC3TopSteinerInputDifferenceMass L width hL hw top top' M M' h κ F
    (∑' r, γ^r*a top M r) ≤ A → (∑' r, γ^r*a top' M' r) ≤ A' →
    (∑' r, γ^r*d r) ≤ B →
    ζ^2 * (τ * ∑' r, γ^r*D r 0 4) ≤ γ *
      ((2 * ENNReal.ofReal C) * (τ * referenceUV_uvIrrelevantJointMass γ ζ D) +
        (τ * ζ^2 * ENNReal.ofReal (F^4)) * (256*e*(B*A+A'*B))) := by
  classical
  intro v e a d τ ζ F D hA hA' hB
  let m {q : ℕ} (ν : VectorMeasure ((Fin 4 ⊕ Fin q) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂ν.variation
  let U {q : ℕ} (t : NativeUVC3TopDilation) (n r : ℕ) (χ : Fin q → Bool) (α : Fin 4 → Bool × Bool) :=
    nativeUVC3TopCoefficient L width hL hw t h n r χ α (.inl 0)
  let W {q : ℕ} (r : ℕ) (χ : Fin q → Bool) (α : Fin 4 → Bool × Bool) :=
    m (U top M r χ α - U top' M' r χ α)
  let noSource : Fin 0 → Bool := Fin.elim0
  let χ₂ : Fin 2 → Bool := fun i => Fin.addCases noSource (fun j : Fin 2 => decide (j = 0)) i
  let P r := ∑ k ∈ Finset.range (r+1), (d k * a top M (r-k) + a top' M' k * d (r-k))
  let c := 2 * ENNReal.ofReal C
  let b := 256 * e
  have hP : (∑' r, γ^r*P r) ≤ B*A+A'*B := by
    unfold P
    simp only [Finset.sum_add_distrib, mul_add, ENNReal.tsum_add]
    exact add_le_add (referenceUV_weighted_convolution_tsum_le γ d (a top M) B A hB hA)
      (referenceUV_weighted_convolution_tsum_le γ (a top' M') d A' B hA' hB)
  have hW (r : ℕ) (α : Fin 4 → Bool × Bool) :
      W (r+1) noSource α ≤ c * W r χ₂ α + e*P r := by
    let product t n := nativeUVC3TopQuarticProduct r L hL t h n width hw α (.inl 0)
    have H := nativeUVC3TopQuartic_couplingDerivative_difference_norm_le r L width hL hw hside
      top top' h M M' hh hh' C hC hbound κ hκ (.inl 0) α
    change ((r+1 : ℕ) : ℝ≥0∞) * W (r+1) noSource α ≤
      c*W r χ₂ α + m (product top M - product top' M') at H
    have hPr := nativeUVC3TopQuarticProduct_difference_mass_le r L width hL hw top top' h M M'
      hv κ hκ α (.inl 0)
    change m (product top M - product top' M') ≤ e*P r at hPr
    have h1 : (1 : ℝ≥0∞) ≤ ((r+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ r+1 by omega)
    exact (le_mul_of_one_le_left' h1).trans (H.trans (add_le_add le_rfl hPr))
  have hD {q : ℕ} (r : ℕ) : D r q 4 = ENNReal.ofReal (F^4) * ∑ χ : Fin q → Bool, ∑ α, W r χ α := by
    unfold D nativeUVC3TopSteinerInputDifferenceMass
    rw [dif_pos (by decide : 2 ≤ (4 : ℕ) ∧ Even (4 : ℕ))]
    apply congrArg (ENNReal.ofReal (F^4) * ·)
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro α _
    have hpin : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (4+q)) : Fin 4 ⊕ Fin q) = .inl 0 := by
      apply finSumFinEquiv.injective
      exact (finSumFinEquiv.apply_symm_apply _).trans (Fin.ext rfl)
    rw [hpin]
    unfold W U m
    rw [← VectorMeasure.variation_neg, neg_sub]
  have hs (r : ℕ) : D (r+1) 0 4 ≤ c*D r 2 4 + ENNReal.ofReal (F^4)*(b*P r) := by
    rw [hD, hD]
    have hno (χ : Fin 0 → Bool) : χ = noSource := Subsingleton.elim _ _
    simp only [Fintype.sum_unique, hno]
    have hχ : (∑ α, W r χ₂ α) ≤ ∑ χ, ∑ α, W r χ α :=
      Finset.single_le_sum (f := fun χ => ∑ α, W r χ α) (fun _ _ => zero_le) (Finset.mem_univ χ₂)
    calc
      _ ≤ ENNReal.ofReal (F^4) * ∑ α, (c * W r χ₂ α + e*P r) :=
        mul_le_mul' le_rfl (Finset.sum_le_sum fun α _ => hW r α)
      _ = ENNReal.ofReal (F^4) * (c * (∑ α, W r χ₂ α) + b*P r) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, Nat.reducePow, Nat.reduceMul, Nat.cast_ofNat, b]
        rw [mul_assoc (256 : ℝ≥0∞)]
      _ ≤ _ := (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hχ) le_rfl)).trans_eq (by ring)
  have hzero : D 0 0 4 = 0 := by
    unfold D nativeUVC3TopSteinerInputDifferenceMass
    simp only [dite_eq_left (by decide : 2 ≤ (4 : ℕ) ∧ Even (4 : ℕ)),
      nativeUVC3TopCoefficient_zeroCouplingOrder_at_zeroSources, sub_self, VectorMeasure.variation_zero,
      lintegral_zero_measure, Finset.sum_const_zero, mul_zero]
  have htrace : (∑' r, γ^r*(ζ^2*D r 2 4)) ≤ referenceUV_uvIrrelevantJointMass γ ζ D := by
    have hi : referenceUV_uvIrrelevantPair 2 4 := by decide
    unfold referenceUV_uvIrrelevantJointMass referenceUV_uvJointMass
    apply ENNReal.tsum_le_tsum
    intro r
    refine le_trans ?_ (ENNReal.le_tsum 2)
    refine le_trans ?_ (ENNReal.le_tsum 4)
    simp only [ite_eq_left hi, mul_assoc, le_rfl]
  rw [tsum_eq_zero_add' ENNReal.summable, hzero, mul_zero, zero_add]
  calc
    _ = ∑' r, (ζ^2*τ) * (γ^(r+1)*D (r+1) 0 4) := by rw [ENNReal.tsum_mul_left, mul_assoc]
    _ ≤ ∑' r, γ*(c*(τ*(γ^r*(ζ^2*D r 2 4))) + (τ*ζ^2*ENNReal.ofReal (F^4))*(b*(γ^r*P r))) := by
      apply ENNReal.tsum_le_tsum
      intro r
      refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hs r))).trans_eq ?_
      rw [pow_succ]
      ring
    _ ≤ _ := by
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_add, b, c]
      exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl htrace))
        (mul_le_mul' le_rfl (mul_le_mul' le_rfl hP)))

end TiltedIsing.Impl.Reference
