-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSmoothedReadout
import TiltedIsing.Impl.Reference.NativeUVInputC3TopHigherScalarUniform
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopCompactBudgets
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopCalibratedCutoff
import Mathlib.Tactic

/-! # Compact-width cutoff removal of the smoothed quadratic scalar -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem uvScale_le_cutoffRate (M : ℕ) :
    referenceUV_uvNormScale (M : ℤ) ≤ (3/4 : ℝ≥0∞)^M := by
  unfold referenceUV_uvNormScale
  have he : (2 : ℝ)^(-2*(M : ℤ)) = (1/4 : ℝ)^M := by
    rw [zpow_mul, zpow_natCast]
    norm_num
  rw [he, ENNReal.ofReal_pow (by norm_num)]
  apply pow_le_pow_left' _ M
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_ofReal]

private theorem fourSourceOrderMass_symm
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (t u : NativeUVC3TopDilation) (m n : ℕ) (κ : ℝ) (r : ℕ) :
    nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw t u 0 m n κ r =
      nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw u t 0 n m κ r := by
  unfold nativeUVC3TopFourSourceDifferenceOrderMass
  apply Finset.sum_congr rfl
  intro c _
  let U t m := nativeUVC3TopCoefficient L width hL hw t 0 m r c
    (Fin.elim0 : Fin 0 → Bool × Bool) (.inr 1)
  change (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(U t m-U u n).variation) =
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(U u n-U t m).variation
  rw [← neg_sub (U u n) (U t m), VectorMeasure.variation_neg]

/-- The one-Gaussian-smoothed quadratic has a uniform weighted cutoff
estimate before taking the plane limit. The free contribution and the
interacting four-source input are both taken from the same band. -/
theorem nativeUVC3TopSmoothed_cutoff_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ κ > 0, ∃ γ > 0, ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
      ∀ (top top' : NativeUVC3TopDilation) (M M' : ℕ), M ≤ M' →
      ∀ χ : Fin 2 → Bool,
        (∑' r, ENNReal.ofReal γ^r * ∫⁻ x, ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖)
          ∂(nativeUVC3TopSmoothed L width hL (hpos hw) top' M' r χ -
            nativeUVC3TopSmoothed L width hL (hpos hw) top M r χ).variation) ≤
          A*(3/4 : ℝ≥0∞)^M := by
  obtain ⟨κ₄,hκ₄,b,_,γ₄,hγ₄,A₄,hA₄,H₄⟩ :=
    nativeUVC3TopHigherScalar_cutoff_on_compact K hK hpos ε hε hsmall
  obtain ⟨κ₀,B₀,hκ₀,hB₀,H₀⟩ := nativeUVC3TopSmoothedScalarOrder_zero_le_on_compact K hK hpos
  obtain ⟨κ₁,B₁,hκ₁,_,H₁⟩ := nativeUVC3TopSmoothedScalarDifferenceOrder_zero_le_on_compact K hK hpos
  let κ := min κ₄ (min κ₀ κ₁)
  have hκ : 0 < κ := lt_min hκ₄ (lt_min hκ₀ hκ₁)
  obtain ⟨C,V,_,hC,_,_,hV⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK hpos κ hκ.le
  let T := ENNReal.ofReal (b⁻¹^4)*A₄
  let Z := 576*ENNReal.ofReal C*ENNReal.ofReal V
  let Y := 2*(4*ENNReal.ofReal B₀+Z*T)
  let A := 2*(4*ENNReal.ofReal B₁+Z*T)
  have hY : 128*Y ≠ ⊤ := by unfold Y Z T; finiteness
  have hA : A ≠ ⊤ := by unfold A Z T; finiteness
  obtain ⟨_,_,δ,hδ,_,hRadius⟩ := cutoffRadius 1 zero_lt_one (128*Y) hY
  let γ := min γ₄ δ
  have hγ : 0 < γ := lt_min hγ₄ hδ
  let G := ENNReal.ofReal γ
  obtain ⟨hG,_,hSmall⟩ := hRadius γ hγ.le (min_le_right _ _)
  have hYY : G*64*(Y+Y) ≤ 1/2 :=
    (show G*64*(Y+Y) = G*(128*Y) by ring).le.trans hSmall
  refine ⟨κ,hκ,γ,hγ,A,hA,?_⟩
  intro width hw L _ hL hside top top' M M' hcut χ
  let v := nativeUVTorusPotential L width hL (hpos hw)
  have hv := hV width hw L hL hside
  let unit : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let θ := (3/4 : ℝ≥0∞)
  let V₀ := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation
  have hZ : 576 * ENNReal.ofReal C * V₀ ≤ Z := mul_le_mul' le_rfl hv.variation
  let D t u m n := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL (hpos hw)
    hv.continuous t u 0 m n κ
  have htrace t u m n (hmn : m ≤ n) :
      (∑' r, G^r * nativeUVC3TopFourSourceDifferenceOrderMass L width hL (hpos hw)
        t u 0 m n κ r) ≤ T*θ^m := by
    rw [nativeUVC3TopFourSourceDifferenceOrderMass_series L width hL (hpos hw) t u 0 m n κ G]
    refine (scalarSeries_le_of_exponent_le (by norm_num : 0 < 4) L (min_le_left _ _) G _).trans ?_
    refine (ENNReal.tsum_le_tsum fun r => mul_le_mul'
      (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (min_le_left γ₄ δ)) r) le_rfl).trans ?_
    simpa only [T, θ, Nat.sub_zero, referenceUV_uvScalarSeries] using (H₄ width hw L hL hside t u 0 m n (by omega) hmn 4 (by omega) 1)
  have hfree t m : D t unit m 0 0 ≤ 4*ENNReal.ofReal B₀ := by
    refine (smoothedOrderMass_le_of_exponent_le L width hL (hpos hw) hv.continuous
      t unit 0 m 0 ((min_le_right _ _ : κ ≤ min κ₀ κ₁).trans (min_le_left _ _)) 0).trans ?_
    simpa only [referenceUV_uvNormScale, Nat.cast_zero, Int.cast_zero, mul_zero, zpow_zero, ENNReal.ofReal_one, mul_one] using
      H₀ width hw L hL hside t 0 m (by omega) hv.continuous
  have habs t m : (∑' r, G^r * D t unit m 0 r) ≤ Y := by
    let Y' := 2*(4*ENNReal.ofReal B₀+G*((576*ENNReal.ofReal C*V₀)*T))
    have hY' : Y' ≤ Y :=
      mul_le_mul' le_rfl (add_le_add le_rfl
        ((mul_le_of_le_one_left' hG).trans (mul_le_mul' hZ le_rfl)))
    have hsm : G*64*Y' ≤ 1/2 := (mul_le_mul' le_rfl (hY'.trans (le_add_left le_rfl))).trans hYY
    have htrace' : (∑' r, G^r * nativeUVC3TopFourSourceDifferenceOrderMass L width hL (hpos hw)
        t unit 0 m 0 κ r) ≤ T := by
      have H := htrace unit t 0 m (by omega)
      rw [pow_zero, mul_one] at H
      simpa only [fourSourceOrderMass_symm L width hL (hpos hw) unit t 0 m κ] using H
    have H := nativeUVC3TopSmoothedScalarSeries_le_of_fourSourceMass L width hL (hpos hw)
      t 0 m (by omega) hv.continuous hv.even C hC hv.supNorm κ hκ.le G (4*ENNReal.ofReal B₀) T
      (hfree t m) htrace' hsm
    exact H.trans hY'
  have hfreeDiff : D top top' M M' 0 ≤ (4*ENNReal.ofReal B₁)*θ^M := by
    refine (smoothedOrderMass_le_of_exponent_le L width hL (hpos hw) hv.continuous
      top top' 0 M M' ((min_le_right _ _ : κ ≤ min κ₀ κ₁).trans (min_le_right _ _)) 0).trans ?_
    exact (H₁ width hw L hL hside top top' 0 M M' (by omega) hcut hv.continuous).trans
      (mul_le_mul' le_rfl (uvScale_le_cutoffRate M))
  have H := nativeUVC3TopSmoothedScalarDifferenceSeries_le_of_fourSourceMass L width hL (hpos hw)
    top top' 0 M M' (by omega) (by omega) hv.continuous hv.even C hC hv.supNorm κ hκ.le G
    ((4*ENNReal.ofReal B₁)*θ^M) (T*θ^M) Y Y hfreeDiff (htrace top top' M M' hcut)
    (habs top' M') (habs top M) hYY
  refine (ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl ?_).trans (H.trans ?_)
  · rw [← neg_sub, VectorMeasure.variation_neg]
    exact nativeUVC3TopSmoothed_difference_lifted_le L width hL (hpos hw) top top' M M' r χ κ hv.continuous
  · refine (mul_le_mul' le_rfl (add_le_add le_rfl
      ((mul_le_of_le_one_left' hG).trans (mul_le_mul' hZ le_rfl)))).trans_eq ?_
    unfold A
    ring

end TiltedIsing.Impl.Reference
