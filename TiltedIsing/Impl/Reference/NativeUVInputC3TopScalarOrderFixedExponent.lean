-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarSeries
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeScalarFixedExponent
import Mathlib.Tactic

/-! # Scalar zeroth-order budgets at a prescribed spatial rate -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The compact-width free bound supplies the order-zero term of the
absolute scalar bootstrap at every lower scale. -/
theorem nativeUVC3TopSmoothedScalarOrder_zero_le_on_compact_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hf : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (ht : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L),
      1 ≤ L → ∀ (top : NativeUVC3TopDilation) (h M : ℕ), h ≤ M →
      ∀ (hv : Continuous (nativeUVTorusPotential L width hL (hpos hw))),
      nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL (hpos hw) hv
        top ⟨1, by norm_num⟩ h M h κ 0 ≤
        (4 * ENNReal.ofReal C) * referenceUV_uvNormScale (h : ℤ) := by
  obtain ⟨C, hC, hfree⟩ := nativeUVC3TopSmoothedScalarCoefficient_free_bound_of_exponent K hK hpos κ hκ hf ht
  refine ⟨C, hC, ?_⟩
  intro width hw L _ hL hL₁ top h M hh hv
  rw [nativeUVC3TopSmoothedScalarDifferenceOrderMass_empty L width hL (hpos hw) hv top h M κ 0]
  calc
    _ ≤ ∑ _χ : Fin 2 → Bool, ENNReal.ofReal (C*(1/4 : ℝ)^h) :=
      Finset.sum_le_sum fun χ _ => hfree width hw L hL hL₁ top h M hh χ (.inr 1) hv
    _ = _ := by
      have hpow : (2 : ℝ)^(-2*(h : ℤ)) = (1/4 : ℝ)^h := by
        rw [show -2*(h : ℤ) = (-2 : ℤ)*(h : ℤ) by ring, zpow_mul, zpow_natCast]
        norm_num
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.reducePow, Nat.cast_ofNat, referenceUV_uvNormScale,
        hpow, ENNReal.ofReal_mul hC.le, mul_assoc]

/-- At order zero the transported signed cutoff difference gains
two powers of the first upper scale, uniformly on compact widths. -/
theorem nativeUVC3TopSmoothedScalarDifferenceOrder_zero_le_on_compact_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hf : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (ht : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L),
      1 ≤ L → ∀ (top top' : NativeUVC3TopDilation) (h M M' : ℕ), h ≤ M → M ≤ M' →
      ∀ (hv : Continuous (nativeUVTorusPotential L width hL (hpos hw))),
      nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL (hpos hw) hv
        top top' h M M' κ 0 ≤
        (4 * ENNReal.ofReal C) * referenceUV_uvNormScale (M : ℤ) := by
  obtain ⟨C, hC, hfree⟩ := nativeUVC3TopSmoothedScalarCoefficient_free_cutoff_of_exponent K hK hpos κ hκ hf ht
  refine ⟨C, hC, ?_⟩
  intro width hw L _ hL hL₁ top top' h M M' hh hM hv
  unfold nativeUVC3TopSmoothedScalarDifferenceOrderMass
  calc
    _ ≤ ∑ _χ : Fin 2 → Bool, ENNReal.ofReal (C*(1/4 : ℝ)^M) := by
      refine Finset.sum_le_sum fun χ _ => ?_
      let v := nativeUVTorusPotential L width hL (hpos hw)
      let α : Fin 0 → Bool × Bool := Fin.elim0
      let U t n := nativeUVC3TopCoefficient L width hL (hpos hw) t h n 0 χ α (.inr 1)
      change nativeUVC3TopSmoothedScalarMass L κ v hv (U top M-U top' M') ≤ _
      have hneg : nativeUVC3TopSmoothedScalarMass L κ v hv (U top M-U top' M') =
          nativeUVC3TopSmoothedScalarMass L κ v hv (U top' M'-U top M) := by
        conv_lhs => rw [← neg_sub (U top' M') (U top M)]
        simp only [nativeUVC3TopSmoothedScalarMass, map_neg, VectorMeasure.variation_neg]
      exact hneg.le.trans (hfree width hw L hL hL₁ top top' h M M' hh hM χ (.inr 1) hv)
    _ = _ := by
      have hpow : (2 : ℝ)^(-2*(M : ℤ)) = (1/4 : ℝ)^M := by
        rw [show -2*(M : ℤ) = (-2 : ℤ)*(M : ℤ) by ring, zpow_mul, zpow_natCast]
        norm_num
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, Nat.reducePow, Nat.cast_ofNat, referenceUV_uvNormScale,
        hpow, ENNReal.ofReal_mul hC.le, mul_assoc]

end TiltedIsing.Impl.Reference
