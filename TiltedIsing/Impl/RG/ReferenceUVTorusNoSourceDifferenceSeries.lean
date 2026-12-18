-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusNoSourceDifferenceMass
public import TiltedIsing.Impl.RG.ReferenceUVTorusQuarticProductDifference
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import Mathlib.Tactic

/-! # Summing the actual quadratic and quartic cutoff differences -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

private theorem noSourceDifference_zero
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) {f : ℕ} (j : Fin f) :
    referenceUV_torusNoSourceDifferenceOrderMass 0 L hL M h n p v κ j = 0 := by
  simp [referenceUV_torusNoSourceDifferenceOrderMass, referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources]

/-- The quadratic cutoff series is controlled by the signed
two-source quadratic trace comparison. -/
theorem referenceUV_torusQuadraticDifferenceSeries_le_of_traceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n p : ℕ) (hn : h+(n : ℤ) ≤ M) (hp : h+(p : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (j : Fin 2) (γ T : ℝ≥0∞)
    (hT : (∑' r, γ^r*referenceUV_torusTwoSourceFermionDifferenceOrderMass r L hL M h n p v κ j) ≤ T) :
    (∑' r, γ^r*referenceUV_torusNoSourceDifferenceOrderMass r L hL M h n p v κ j) ≤
      γ*(2*ENNReal.ofReal C*T) := by
  classical
  let u : Finset (Fin (2*1)) := Finset.univ
  have hu : u.card = 2 := rfl
  let χ₀ : Fin 0 → Bool := Fin.elim0
  let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 0) L κ
  let t (r : ℕ) := referenceUV_torusTwoSourceFermionDifferenceOrderMass r L hL M h n p v κ j
  let z (r : ℕ) := referenceUV_torusNoSourceDifferenceOrderMass r L hL M h n p v κ j
  let a := 2*ENNReal.ofReal C
  have hs (r : ℕ) : z (r+1) ≤ a*t r := by
    let U (α : Fin 2 → Bool × Bool) (i : ℕ) :=
      referenceUV_torusCoefficient (r := r+1) L hL v χ₀ α M h i (.inl j)
    let V (α : Fin 2 → Bool × Bool) (i : ℕ) :=
      referenceUV_torusCoefficientTrace (r := r) L hL v χ₀ α M h i (.inl j)
    let m (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) := ∫⁻ x, w x ∂μ.variation
    have H (α : Fin 2 → Bool × Bool) : m (U α n-U α p) ≤ m (V α n-V α p) := by
      have he (i : ℕ) (hi : h+(i : ℤ) ≤ M) : (↑(r+1) : ℂ) • U α i = V α i :=
        referenceUV_torusQuadratic_couplingDerivative r L hL M h i hi v hv hev u hu (.inl j) α
      have hf : (↑(r+1) : ℂ) • (U α n-U α p) = V α n-V α p := by rw [smul_sub, he n hn, he p hp]
      have hm : m ((↑(r+1) : ℂ) • (U α n-U α p)) =
          (↑(r+1 : ℕ) : ℝ≥0∞)*m (U α n-U α p) := by
        unfold m
        rw [VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast]
        rfl
      have h₁ : (1 : ℝ≥0∞) ≤ (↑(r+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ r+1 by omega)
      exact (le_mul_of_one_le_left' h₁).trans_eq (hm.symm.trans (congrArg m hf))
    exact (Finset.sum_le_sum fun α _ => H α).trans
      (referenceUV_torusNoSourceTrace_difference_sumMass_le r L hL M h n p v hv C hC hbound κ hκ j)
  change (∑' r, γ^r*z r) ≤ γ*(a*T)
  have h₀ : z 0 = 0 := noSourceDifference_zero L hL M h n p v κ j
  rw [tsum_eq_zero_add' ENNReal.summable, h₀, mul_zero, zero_add]
  calc
    _ ≤ ∑' r, (γ*a)*(γ^r*t r) := by
      apply ENNReal.tsum_le_tsum
      intro r
      exact (mul_le_mul' le_rfl (hs r)).trans_eq (by rw [pow_succ]; ac_rfl)
    _ ≤ _ := by rw [ENNReal.tsum_mul_left, ← mul_assoc γ a T]; exact mul_le_mul' le_rfl hT

/-- The quartic cutoff series is linear in the trace difference
and in the signed marked-source difference. -/
theorem referenceUV_torusQuarticDifferenceSeries_le_of_traceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n p : ℕ) (hn : h+(n : ℤ) ≤ M) (hp : h+(p : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖v z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (j : Fin 4) (γ T A A' D : ℝ≥0∞)
    (hT : (∑' r, γ^r*referenceUV_torusTwoSourceFermionDifferenceOrderMass r L hL M h n p v κ j) ≤ T)
    (hA : (∑' r, γ^r*referenceUV_torusOneSourceOrderMass r L hL M h n v κ) ≤ A)
    (hA' : (∑' r, γ^r*referenceUV_torusOneSourceOrderMass r L hL M h p v κ) ≤ A')
    (hD : (∑' r, γ^r*referenceUV_torusOneSourceDifferenceOrderMass r L hL M h n p v κ) ≤ D) :
    let e := ∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))
    (∑' r, γ^r*referenceUV_torusNoSourceDifferenceOrderMass r L hL M h n p v κ j) ≤
      γ*(2*ENNReal.ofReal C*T+256*e*(D*A+A'*D)) := by
  classical
  intro e
  let z (r : ℕ) := referenceUV_torusNoSourceDifferenceOrderMass r L hL M h n p v κ j
  let t (i r : ℕ) := referenceUV_torusOneSourceOrderMass r L hL M h i v κ
  let d (r : ℕ) := referenceUV_torusOneSourceDifferenceOrderMass r L hL M h n p v κ
  let F (r : ℕ) := referenceUV_torusTwoSourceFermionDifferenceOrderMass r L hL M h n p v κ j
  let P (r : ℕ) := ∑ k ∈ Finset.range (r+1), (d k*t n (r-k)+t p k*d (r-k))
  let a := 2*ENNReal.ofReal C
  let b := 256*e
  have hs (r : ℕ) : z (r+1) ≤ a*F r+b*P r := by
    let w := referenceUV_torusSteinerWeight (I := Fin 4 ⊕ Fin 0) L κ
    let m (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) := ∫⁻ x, w x ∂μ.variation
    let T (α : Fin 4 → Bool × Bool) (i : ℕ) :=
      referenceUV_torusCoefficientTrace (r := r) L hL v (Fin.elim0 : Fin 0 → Bool) α M h i (.inl j)
    let W (α : Fin 4 → Bool × Bool) (i : ℕ) :=
      referenceUV_torusCoefficient (r := r+1) L hL v (Fin.elim0 : Fin 0 → Bool) α M h i (.inl j)
    have hterm (α : Fin 4 → Bool × Bool) : m (W α n-W α p) ≤ m (T α n-T α p)+e*P r := by
      let Q (i : ℕ) := referenceUV_torusQuarticProduct r L hL M h i v α (.inl j)
      have hd (i : ℕ) (hi : h+(i : ℤ) ≤ M) : (↑(r+1) : ℂ) • W α i = T α i+Q i :=
        referenceUV_torusQuartic_couplingDerivative r L hL M h i hi v hv hev α (.inl j)
      have he : (↑(r+1) : ℂ) • (W α n-W α p) = (T α n-T α p)+(Q n-Q p) := by
        rw [smul_sub, hd n hn, hd p hp, add_sub_add_comm]
      have hscale : m ((↑(r+1) : ℂ) • (W α n-W α p)) = (↑(r+1 : ℕ) : ℝ≥0∞)*m (W α n-W α p) := by
        unfold m
        rw [VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast]
        rfl
      have h₁ : (1 : ℝ≥0∞) ≤ (↑(r+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ r+1 by omega)
      calc
        _ ≤ (↑(r+1 : ℕ) : ℝ≥0∞)*m (W α n-W α p) := le_mul_of_one_le_left' h₁
        _ = m ((T α n-T α p)+(Q n-Q p)) := hscale.symm.trans (congrArg m he)
        _ ≤ m (T α n-T α p)+m (Q n-Q p) :=
          (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
        _ ≤ _ := add_le_add le_rfl (referenceUV_torusQuarticProduct_difference_mass_le
          r L hL M h n p v hv κ hκ α (.inl j))
    change (∑ α, m (W α n-W α p)) ≤ _
    refine (Finset.sum_le_sum (fun α _ => hterm α)).trans ?_
    rw [Finset.sum_add_distrib]
    apply add_le_add
    · exact referenceUV_torusNoSourceTrace_difference_sumMass_le r L hL M h n p v hv C hC hbound κ hκ j
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, Nat.reducePow, Nat.reduceMul, Nat.cast_ofNat]
      exact (mul_assoc _ _ _).ge
  have hP : (∑' r, γ^r*P r) ≤ D*A+A'*D := by
    unfold P
    simp only [Finset.sum_add_distrib, mul_add, ENNReal.tsum_add]
    exact add_le_add (referenceUV_weighted_convolution_tsum_le γ d (t n) D A hD hA)
      (referenceUV_weighted_convolution_tsum_le γ (t p) d A' D hA' hD)
  change (∑' r, γ^r*z r) ≤ γ*(a*T+b*(D*A+A'*D))
  have h₀ : z 0 = 0 := noSourceDifference_zero L hL M h n p v κ j
  rw [tsum_eq_zero_add' ENNReal.summable, h₀, mul_zero, zero_add]
  calc
    _ ≤ ∑' r, γ*(a*(γ^r*F r)+b*(γ^r*P r)) := by
      apply ENNReal.tsum_le_tsum
      intro r
      exact (mul_le_mul' le_rfl (hs r)).trans_eq (by rw [pow_succ]; ring)
    _ ≤ _ := by
      simp only [ENNReal.tsum_mul_left, ENNReal.tsum_add]
      exact mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hT) (mul_le_mul' le_rfl hP))

end TiltedIsing.Impl.RG
