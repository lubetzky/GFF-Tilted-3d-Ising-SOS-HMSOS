-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusQuarticProductMass
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import Mathlib.Tactic

/-! # Summing the actual no-source trace and product equations -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- The quadratic no-source series is controlled by the two-source
quadratic trace series, with one power of the bare coupling. -/
theorem referenceUV_torusQuadraticSeries_le_of_traceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h+(n : ℤ) ≤ M) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (j : Fin 2) (γ T : ℝ≥0∞)
    (hT : (∑' r, γ^r*referenceUV_torusTwoSourceFermionOrderMass r L hL M h n v κ j) ≤ T) :
    (∑' r, γ^(r+1)*referenceUV_torusNoSourceOrderMass (r+1) L hL M h n v κ j) ≤
      γ*(2*ENNReal.ofReal C*T) := by
  let t (r : ℕ) := referenceUV_torusTwoSourceFermionOrderMass r L hL M h n v κ j
  let a := 2*ENNReal.ofReal C
  calc
    _ ≤ ∑' r, (γ*a)*(γ^r*t r) := by
      apply ENNReal.tsum_le_tsum
      intro r
      exact (mul_le_mul' le_rfl (referenceUV_torusQuadraticOrderMass_succ_le
        r L hL M h n hM v hv hev C hC hbound κ hκ j)).trans_eq (by rw [pow_succ]; unfold t a; ac_rfl)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ← mul_assoc γ (2*ENNReal.ofReal C) T]
      exact mul_le_mul' le_rfl hT

set_option backward.isDefEq.respectTransparency false in
/-- The quartic derivative estimate at fixed coupling order. The
trace budget is separate from the marked-source convolution. -/
theorem referenceUV_torusQuarticOrderMass_succ_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h+(n : ℤ) ≤ M) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (j : Fin 4) :
    let e := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))
    let t (k : ℕ) := referenceUV_torusOneSourceOrderMass k L hL M h n v κ
    referenceUV_torusNoSourceOrderMass (r+1) L hL M h n v κ j ≤
      2*ENNReal.ofReal C*referenceUV_torusTwoSourceFermionOrderMass r L hL M h n v κ j +
        256*e*∑ k ∈ Finset.range (r+1), t k*t (r-k) := by
  intro e t
  let w := referenceUV_torusSteinerWeight (I := Fin 4 ⊕ Fin 0) L κ
  let K := e * ∑ k ∈ Finset.range (r+1), t k*t (r-k)
  let m (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) := ∫⁻ x, w x ∂μ.variation
  let T (α : Fin 4 → Bool × Bool) :=
    referenceUV_torusCoefficientTrace (r := r) L hL v (Fin.elim0 : Fin 0 → Bool)
      α M h n (.inl j)
  let W (α : Fin 4 → Bool × Bool) :=
    referenceUV_torusCoefficient (r := r+1) L hL v (Fin.elim0 : Fin 0 → Bool)
      α M h n (.inl j)
  have hterm (α : Fin 4 → Bool × Bool) : m (W α) ≤ m (T α)+K := by
    let P := referenceUV_torusQuarticProduct r L hL M h n v α (.inl j)
    have eq : (↑(r+1) : ℂ) • W α = T α + P :=
      referenceUV_torusQuartic_couplingDerivative r L hL M h n hM v hv hev α (.inl j)
    have hscale : m ((↑(r+1) : ℂ) • W α) = (↑(r+1 : ℕ) : ℝ≥0∞)*m (W α) := by
      unfold m
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast]
      rfl
    have h1 : (1 : ℝ≥0∞) ≤ (↑(r+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ r+1 by omega)
    calc
      _ ≤ (↑(r+1 : ℕ) : ℝ≥0∞)*m (W α) := le_mul_of_one_le_left' h1
      _ = m (T α+P) := hscale.symm.trans (congrArg m eq)
      _ ≤ m (T α)+m P :=
        (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
      _ ≤ _ := add_le_add le_rfl (referenceUV_torusQuarticProduct_mass_le r L hL M h n v hv κ hκ α _)
  unfold referenceUV_torusNoSourceOrderMass
  calc
    _ ≤ ∑ α, (m (T α)+K) := Finset.sum_le_sum fun α _ => hterm α
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply add_le_add
      · exact referenceUV_torusNoSourceTrace_sumMass_le r L hL M h n v hv C hC hbound κ hκ j
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, Nat.reducePow, Nat.reduceMul, Nat.cast_ofNat]
        rw [mul_assoc]

/-- Beyond its bare order the actual quartic series gains one
positive-order marked coefficient in each product contribution. -/
theorem referenceUV_torusQuarticRemainderSeries_le_of_traceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h+(n : ℤ) ≤ M) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (j : Fin 4) (γ T B R : ℝ≥0∞)
    (hT : (∑' r, γ^r*referenceUV_torusTwoSourceFermionOrderMass r L hL M h n v κ j) ≤ T)
    (hB : (∑' r, γ^r*referenceUV_torusOneSourceOrderMass r L hL M h n v κ) ≤ B)
    (hR : (∑' r, γ^(r+1)*referenceUV_torusOneSourceOrderMass (r+1) L hL M h n v κ) ≤ R) :
    let e := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))
    (∑' r, γ^(r+2)*referenceUV_torusNoSourceOrderMass (r+2) L hL M h n v κ j) ≤
      γ*(2*ENNReal.ofReal C*T + 256*e*(2*B*R)) := by
  intro e
  let f (r : ℕ) := referenceUV_torusTwoSourceFermionOrderMass r L hL M h n v κ j
  let t (r : ℕ) := referenceUV_torusOneSourceOrderMass r L hL M h n v κ
  let E (r : ℕ) := ∑ k ∈ Finset.range (r+1), t k*t (r-k)
  let a := 2*ENNReal.ofReal C
  let b := 256*e
  have hT' : (∑' r, γ^(r+1)*f (r+1)) ≤ T := by
    apply le_trans _ hT
    conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
    exact le_add_left le_rfl
  have hE : (∑' r, γ^(r+1)*E (r+1)) ≤ 2*B*R :=
    referenceUV_weighted_positive_convolution_tsum_le γ t B R hB hR
  calc
    _ ≤ ∑' r, γ*(a*(γ^(r+1)*f (r+1)) + b*(γ^(r+1)*E (r+1))) := by
      apply ENNReal.tsum_le_tsum
      intro r
      refine (mul_le_mul' le_rfl (referenceUV_torusQuarticOrderMass_succ_le
        (r+1) L hL M h n hM v hv hev C hC hbound κ hκ j)).trans_eq ?_
      change γ^(r+2)*(a*f (r+1)+b*E (r+1)) = _
      rw [pow_succ' γ (r+1)]
      ring
    _ ≤ _ := by
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hT') (mul_le_mul' le_rfl hE))

end TiltedIsing.Impl.RG
