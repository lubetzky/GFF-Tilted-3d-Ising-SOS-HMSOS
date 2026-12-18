-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceSplitDifference
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceDerivativePinned
import TiltedIsing.Impl.RG.ReferenceUVTorusCarryNorm
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import Mathlib.Tactic

/-! # Summing the linear cutoff equation for the actual marked source -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The signed trace difference at one coupling order, summed
over the outgoing marked words. -/
@[expose] noncomputable def referenceUV_torusOneSourceTraceDifferenceOrderMass
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ : ℝ) : ℝ≥0∞ :=
  ∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h n (.inl 0) -
        referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h p (.inl 0)).variation

set_option backward.isDefEq.respectTransparency false in
/-- The actual cutoff equation has one signed difference in each
product and the two cutoffs share their zeroth marked coefficient. -/
theorem referenceUV_torusOneSourceDifferenceOrderMass_succ_le
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n p : ℕ) (hn : h+(n : ℤ) ≤ M) (hp : h+(p : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let δt (k : ℕ) := referenceUV_torusOneSourceDifferenceOrderMass k L hL M h n p v κ
    let δy (k : ℕ) := referenceUV_torusSmoothedScalarDifferenceOrderMass k L hL M h n p v hv κ
    let t (k : ℕ) := referenceUV_torusOneSourceOrderMass k L hL M h p v κ
    let y (k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
    δt (r+1) ≤ referenceUV_torusOneSourceTraceDifferenceOrderMass r L hL M h n p v κ +
      128 * ∑ k ∈ Finset.range (r+1), (δt k*y (r-k)+t k*δy (r-k)) := by
  classical
  intro δt δy t y
  let E := ∑ k ∈ Finset.range (r+1), (δt k*y (r-k)+t k*δy (r-k))
  let j : Fin 2 ⊕ Fin 1 := .inl 0
  let w := referenceUV_torusSteinerWeight (I := Fin 2 ⊕ Fin 1) L κ
  let m (μ : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) := ∫⁻ x, w x ∂μ.variation
  let A (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (i : ℕ) :=
    referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h i j
  have hterm (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :
      (∫⁻ x, w x ∂(referenceUV_torusCoefficient (r := r+1) L hL v χ α M h n (.inr 0) -
        referenceUV_torusCoefficient (r := r+1) L hL v χ α M h p (.inr 0)).variation) ≤
      m (A χ α n-A χ α p)+4*E := by
    let U (i : ℕ) := referenceUV_torusCoefficient (r := r+1) L hL v χ α M h i j
    let P (i : ℕ) := referenceUV_torusPinnedSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      r L hL M h i v χ α j
    let Q (i : ℕ) := referenceUV_torusPinnedSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
      r L hL M h i v χ α j
    haveI : Nonempty (Fin ((r+1)+1)) := ⟨⟨0,by omega⟩⟩
    have he := referenceUV_torusCoefficientDifference_steinerMass_reanchor (r := r+1)
      L hL v hv χ α M h n p κ (.inr 0) j
    rw [he]
    have hD (i : ℕ) (hi : h+(i : ℤ) ≤ M) :
        (↑(r+1) : ℂ) • U i = A χ α i+(2 : ℂ) • (P i+Q i) :=
      referenceUV_torusOneSource_couplingDerivative r L hL M h i hi v hv hev χ α j
    have hEq : (↑(r+1) : ℂ) • (U n-U p) =
        (A χ α n-A χ α p)+(2 : ℂ) • ((P n-P p)+(Q n-Q p)) := by
      rw [smul_sub, hD n hn, hD p hp, add_sub_add_comm, ← smul_sub, add_sub_add_comm]
    have hadd (S R : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) : m (S+R) ≤ m S+m R :=
      (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
    have hmul (a : ℕ) (S : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ) :
        m ((a : ℂ) • S) = (a : ℝ≥0∞)*m S := by
      unfold m
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, Complex.nnnorm_natCast]
      rfl
    have h1 : (1 : ℝ≥0∞) ≤ (↑(r+1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (show 1 ≤ r+1 by omega)
    have hPQ := referenceUV_torusOneSourceProduct_mass_difference_le r L hL M h n p v hv hev κ hκ χ α 0
    change m (P n-P p) ≤ E ∧ m (Q n-Q p) ≤ E at hPQ
    calc
      m (U n-U p) ≤ (↑(r+1 : ℕ) : ℝ≥0∞)*m (U n-U p) := le_mul_of_one_le_left' h1
      _ = m ((A χ α n-A χ α p)+(2 : ℂ) • ((P n-P p)+(Q n-Q p))) :=
        (hmul (r+1) _).symm.trans (congrArg m hEq)
      _ ≤ m (A χ α n-A χ α p)+m ((2 : ℂ) • ((P n-P p)+(Q n-Q p))) := hadd _ _
      _ ≤ _ := by
        rw [show m ((2 : ℂ) • ((P n-P p)+(Q n-Q p))) = 2*m ((P n-P p)+(Q n-Q p)) from hmul 2 _]
        exact add_le_add le_rfl (((mul_le_mul' le_rfl (hadd _ _)).trans
          (mul_le_mul' le_rfl (add_le_add hPQ.1 hPQ.2))).trans_eq (by ring))
  unfold δt referenceUV_torusOneSourceDifferenceOrderMass
  refine (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun α _ => hterm χ α).trans_eq ?_
  conv_lhs =>
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool, Fintype.card_prod, nsmul_eq_mul, Nat.reduceMul, Nat.reducePow,
      Nat.cast_ofNat]
  change referenceUV_torusOneSourceTraceDifferenceOrderMass r L hL M h n p v κ + 2*(16*(4*E)) =
    referenceUV_torusOneSourceTraceDifferenceOrderMass r L hL M h n p v κ +128*E
  ring

/-- The summed marked-source difference is linear in the trace
difference and in the smoothed two-source difference. -/
theorem referenceUV_torusOneSourceDifferenceSeries_le_of_traceMass
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n p : ℕ) (hn : h+(n : ℤ) ≤ M) (hp : h+(p : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (κ : ℝ) (hκ : 0 ≤ κ) (γ T Y A D : ℝ≥0∞)
    (hTrace : (∑' r, γ^r*referenceUV_torusOneSourceTraceDifferenceOrderMass r L hL M h n p v κ) ≤ T)
    (hY : (∑' r, γ^r*referenceUV_torusSmoothedScalarOrderMass r L hL M h n v hv κ) ≤ Y)
    (hA : (∑' r, γ^r*referenceUV_torusOneSourceOrderMass r L hL M h p v κ) ≤ A)
    (hD : (∑' r, γ^r*referenceUV_torusSmoothedScalarDifferenceOrderMass r L hL M h n p v hv κ) ≤ D)
    (hsmall : γ*128*Y ≤ 1/2) :
    (∑' r, γ^r*referenceUV_torusOneSourceDifferenceOrderMass r L hL M h n p v κ) ≤
      2*γ*(T+128*A*D) := by
  let δt (k : ℕ) := referenceUV_torusOneSourceDifferenceOrderMass k L hL M h n p v κ
  let δy (k : ℕ) := referenceUV_torusSmoothedScalarDifferenceOrderMass k L hL M h n p v hv κ
  let t (k : ℕ) := referenceUV_torusOneSourceOrderMass k L hL M h p v κ
  let y (k : ℕ) := referenceUV_torusSmoothedScalarOrderMass k L hL M h n v hv κ
  let z (r : ℕ) := referenceUV_torusOneSourceTraceDifferenceOrderMass r L hL M h n p v κ
  let P (r : ℕ) := ∑ k ∈ Finset.range (r+1), t k*δy (r-k)
  let S (r : ℕ) := z r+128*P r
  let B := T+128*A*D
  let K := 2*(γ*B)
  have hS : (∑' r, γ^r*S r) ≤ B := by
    have he (r : ℕ) : γ^r*S r = γ^r*z r+128*(γ^r*P r) := by unfold S; ring
    simp only [he, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    rw [show B = T+128*(A*D) by unfold B; ac_rfl]
    exact add_le_add hTrace (mul_le_mul' le_rfl
      (referenceUV_weighted_convolution_tsum_le γ t δy A D hA hD))
  have hK : (0 : ℝ≥0∞)+γ*B+γ*128*(K*Y+0*K) ≤ K := by
    have he : γ*128*(K*Y+0*K) = (γ*128*Y)*K := by rw [zero_mul, add_zero]; ac_rfl
    have hf : (1/2 : ℝ≥0∞)*K = γ*B := by
      unfold K
      rw [← mul_assoc, div_eq_mul_inv, one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    rw [he, zero_add]
    exact (add_le_add_right ((mul_le_mul' hsmall le_rfl).trans_eq hf) _).trans_eq (two_mul _).symm
  have h := referenceUV_tsum_orderMass_difference_le_of_convolution_recurrence δt (fun _ => 0) y S
    γ 128 0 B 0 Y K
    (referenceUV_torusOneSourceDifferenceOrderMass_zero L hL M h n p v κ).le hS
    (by simp) hY hK (by
      intro r
      have H := referenceUV_torusOneSourceDifferenceOrderMass_succ_le r L hL M h n p hn hp v hv hev κ hκ
      dsimp only at H
      rw [Finset.sum_add_distrib, mul_add] at H
      simpa [S, P, add_assoc, add_comm, add_left_comm] using H)
  exact h.trans_eq (by unfold K B; ac_rfl)

end TiltedIsing.Impl.RG
