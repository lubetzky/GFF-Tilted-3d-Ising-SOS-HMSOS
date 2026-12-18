-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularScalarDerivative
import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarSeries
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import Mathlib.Tactic

/-! # Color-summed scalar bounds by coupling order -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The two-source order mass in a chosen displacement norm, with subtraction
before variation. Comparing to the empty band gives the absolute mass. -/
@[expose] noncomputable def nativeUVC3TopTwoSourceDifferenceOrderMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (A : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ → ℝ≥0∞)
    (top top' : NativeUVC3TopDilation) (h M M' r : ℕ) : ℝ≥0∞ :=
  ∑ c : Fin 2 → Bool,
    let U t n := nativeUVC3TopCoefficient L width hL hw t h n r c
      (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
    A (U top M - U top' M')

/-- The raw and half-smoothed recurrences, summed over the actual
ordered source colors. The unsmoothed equation is needed only at
positive coupling order. -/
theorem nativeUVC3TopTwoSource_halfVarianceOrderMass_succ_le
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (hu : Continuous (nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity))))
    (heu : ∀ z, nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity)) (-z) =
      nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity)) z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let v := nativeUVTorusPotential L width hL hw
    let u := nativeUVTorusPotential L (width / Real.sqrt 2) hL (div_pos hw (by positivity))
    let Q := packet7C3ScalarEdgeMass L κ ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ u)
    let H := nativeUVC3TopSmoothedScalarMass L κ u hu
    let Y := nativeUVC3TopSmoothedScalarMass L κ v hv
    let R := fun U : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ =>
      packet7C3ScalarEdgeMass L κ (U.map (referenceUV_torusScalarDisplacement L))
    let μ := nativeUVC3TopTwoSourceDifferenceOrderMass L width hL hw
    let abs A t n := μ A t ⟨1, by norm_num⟩ h n h
    let diff A := μ A top top' h M M'
    let T := 576 * ENNReal.ofReal C * nativeUVC3TopFourSourceDifferenceOrderMass
      L width hL hw top top' h M M' κ r
    diff R (r+1) ≤ T + 64 * (∑ k ∈ Finset.range (r+1),
        (diff H k * abs H top M (r-k) + abs H top' M' k * diff H (r-k))) ∧
    diff H (r+1) ≤ T*Q + 64 * (∑ k ∈ Finset.range (r+1),
        (diff H k * abs Y top M (r-k) + abs H top' M' k * diff Y (r-k))) := by
  classical
  intro v u Q H Y R μ abs diff T
  let U k t n (c : Fin 2 → Bool) := nativeUVC3TopCoefficient L width hL hw t h n k c
    (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
  have hzero k c : U k ⟨1, by norm_num⟩ h c = 0 :=
    nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices (by omega) L width hL hw hv h c _ _
  have hpair A k l :
      (∑ c : Fin 2 → Bool, ∑ d : Fin 2 → Bool,
        (H (U k top M c-U k top' M' c) * A (U l top M d) +
          H (U k top' M' c) * A (U l top M d-U l top' M' d))) =
        diff H k * abs A top M l + abs H top' M' k * diff A l := by
    unfold diff abs μ nativeUVC3TopTwoSourceDifferenceOrderMass
    change _ = (∑ c, H (U k top M c-U k top' M' c)) * (∑ d, A (U l top M d-U l ⟨1, by norm_num⟩ h d)) +
      (∑ c, H (U k top' M' c-U k ⟨1, by norm_num⟩ h c)) * (∑ d, A (U l top M d-U l top' M' d))
    simp_rw [hzero, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  let E A := ∑ k ∈ Finset.range (r+1),
    (diff H k * abs A top M (r-k) + abs H top' M' k * diff A (r-k))
  let Z := nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top top' h M M' κ r
  have hboundP c :
      R (U (r+1) top M c-U (r+1) top' M' c) ≤ 144 * ENNReal.ofReal C * Z + 16 * E H ∧
      H (U (r+1) top M c-U (r+1) top' M' c) ≤ 144 * ENNReal.ofReal C * Z * Q + 16 * E Y := by
    have hp := nativeUVC3TopTwoSource_halfVariance_derivativeDifference_le r L width hL hw hside
      top top' h M M' hh hh' hv hev hu heu C hC hbound κ hκ c
    dsimp only at hp
    unfold E
    simp_rw [← hpair]
    exact hp
  have hsum (A : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ → ℝ≥0∞) (K F : ℝ≥0∞)
      (H' : ∀ c, A (U (r+1) top M c-U (r+1) top' M' c) ≤ K+16*F) :
      diff A (r+1) ≤ 4*K+64*F := by
    calc
      _ ≤ ∑ _ : Fin 2 → Bool, (K+16*F) := Finset.sum_le_sum fun c _ => H' c
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.reducePow, Nat.cast_ofNat]
        ring
  refine ⟨(hsum R _ _ (fun c => (hboundP c).1)).trans_eq ?_,
    (hsum H _ _ (fun c => (hboundP c).2)).trans_eq ?_⟩ <;> unfold T Z E <;> ring

/-- The positive-order scalar difference is summable once the half-smoothed
differences and absolute half-smoothed inputs have been summed. This estimate
does not use any unweighted bound on the free bubble at coincidence. -/
theorem packet7C3Scalar_positiveDifferenceSeries_le_of_halfVariance
    (d x x' δ t : ℕ → ℝ≥0∞) (γ A A' D T : ℝ≥0∞)
    (hx : (∑' r, γ^r*x r) ≤ A)
    (hx' : (∑' r, γ^r*x' r) ≤ A')
    (hδ : (∑' r, γ^r*δ r) ≤ D)
    (ht : (∑' r, γ^r*t r) ≤ T)
    (hd : ∀ r, d (r+1) ≤ t r + 64 * (∑ k ∈ Finset.range (r+1),
      (δ k*x (r-k) + x' k*δ (r-k)))) :
    (∑' r, γ^(r+1)*d (r+1)) ≤ γ*(T+64*(D*A+A'*D)) := by
  have h₁ := referenceUV_weighted_convolution_tsum_le γ δ x D A hδ hx
  have h₂ := referenceUV_weighted_convolution_tsum_le γ x' δ A' D hx' hδ
  calc
    _ ≤ ∑' r, γ^(r+1)*(t r + 64 * (∑ k ∈ Finset.range (r+1), (δ k*x (r-k) + x' k*δ (r-k)))) :=
      ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl (hd r)
    _ = γ*((∑' r, γ^r*t r) + 64*((∑' r, γ^r*∑ k ∈ Finset.range (r+1), δ k*x (r-k)) +
        ∑' r, γ^r*∑ k ∈ Finset.range (r+1), x' k*δ (r-k))) := by
      simp_rw [pow_succ', Finset.sum_add_distrib]
      have h (r : ℕ) (a b : ℝ≥0∞) :
          γ * γ^r * (t r + 64*(a+b)) = γ*(γ^r*t r + 64*(γ^r*a+γ^r*b)) := by ring
      simp_rw [h]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add ht (mul_le_mul' le_rfl (add_le_add h₁ h₂)))

end TiltedIsing.Impl.Reference
