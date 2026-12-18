-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarOrder
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeScalarBudget
public import TiltedIsing.Impl.Reference.NativeUVInputC3FourSourceBoundary
import all TiltedIsing.Impl.Reference.NativeUVInputC3FourSourceBoundary
import TiltedIsing.Impl.RG.ReferenceUVOrderConvolutionBounds
import Mathlib.Tactic

/-! # Absolute and signed smoothed scalar series on the transported band -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The signed order mass sums to the raw four-source series at the same
pin. This puts the shell memory bound in the coupling recurrence's units. -/
theorem nativeUVC3TopFourSourceDifferenceOrderMass_series
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (κ : ℝ) (γ : ℝ≥0∞) :
    (∑' r, γ^r * nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top top' h M M' κ r) =
      referenceUV_uvScalarSeries L κ γ (fun r (χ : Fin 4 → Bool) α =>
        nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (.inr 1) -
          nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr 1)) := by
  unfold nativeUVC3TopFourSourceDifferenceOrderMass referenceUV_uvScalarSeries
  apply tsum_congr
  intro r
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  simp only [Fintype.sum_unique]
  rw [← VectorMeasure.variation_neg, neg_sub]
  exact congrArg (fun α : Fin 0 → Bool × Bool =>
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂
      (nativeUVC3TopCoefficient L width hL hw top' h M' r χ α (.inr 1) -
        nativeUVC3TopCoefficient L width hL hw top h M r χ α (.inr 1)).variation)
    (Subsingleton.elim _ _)

/-- The four-source input to the absolute coupling recurrence comes from
the transported partial top and the intervening integer shells. -/
theorem nativeUVC3TopFourSourceSeries_le_of_shellMass_and_partialTop
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hL₁ : 1 ≤ L)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hh : h ≤ M)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (κ ε ρ C : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hEdge : ∀ k, h < k → k ≤ M → ∀ ω,
      (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) k ω κ z ∂volume) ≤
        ENNReal.ofReal (C*(2 : ℝ)^(-(k : ℤ)))) (γ B K : ℝ≥0∞) :
    let lam := ENNReal.ofReal (C/1000)
    let τ (k : ℕ) := referenceUV_uvNormScale (k : ℤ)
    let N (k : ℕ) := τ k * referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ k)
      (nativeUVC3TopSteinerInputMass L width hL hw top M k κ (referenceUV_fermionFugacity ε k))
    let W k := fun r (χ : Fin 4 → Bool) (α : Fin 0 → Bool × Bool) =>
      nativeUVC3TopCoefficient L width hL hw top k M r χ α (.inr 1)
    let mass := referenceUV_uvScalarSeries (q := 4) L κ γ
    let Z := nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top ⟨1, by norm_num⟩ h M h κ
    lam*B ≤ 1 → (∀ k, h < k → k ≤ M → N k ≤ B) → mass (W M) ≤ τ M*K →
    (∑' r, γ^r * Z r) ≤
      τ h*(K+ENNReal.ofReal (ρ⁻¹^4)*((1/32 : ℝ≥0∞)*B+lam*B^2/2)) := by
  intro lam τ N W mass Z hB hN hTop
  let D := ENNReal.ofReal (ρ⁻¹^4)*((1/32 : ℝ≥0∞)*B+lam*B^2/2)
  have hSeries := fourSourceSeries_at_depth_le L width hL hw top M h hh κ γ K D 1 hTop
    (fun k hk hkM => fourSourceShell_le_of_mass L width hL hw hL₁ top M k (by omega) hkM hv
      κ ε ρ C hκ hε hρ hC hsmall (hEdge k hk hkM) γ B 1 hB (hN k hk hkM))
  unfold Z
  rw [nativeUVC3TopFourSourceDifferenceOrderMass_series]
  have hz (r : ℕ) (χ : Fin 4 → Bool) (α : Fin 0 → Bool × Bool) :
      nativeUVC3TopCoefficient L width hL hw ⟨1, by norm_num⟩ h h r χ α (.inr 1) = 0 :=
    nativeUVC3TopCoefficient_unit_emptyBand_zero_of_two_vertices (by omega) L width hL hw hv h χ α _
  simpa only [hz, zero_sub, VectorMeasure.variation_neg, referenceUV_uvScalarSeries] using hSeries

/-- The absolute scalar recurrence follows by comparison with the empty
band, whose connected scalar coefficients are zero at every order. -/
theorem nativeUVC3TopSmoothedScalarSeries_le_of_fourSourceMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (γ B T : ℝ≥0∞) :
    let unitTop : NativeUVC3TopDilation := ⟨1, by norm_num⟩
    let v := nativeUVTorusPotential L width hL hw
    let V := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation
    let y := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top unitTop h M h κ
    let z := nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top unitTop h M h κ
    let U := B + γ * ((576 * ENNReal.ofReal C * V) * T)
    y 0 ≤ B → (∑' r, γ^r * z r) ≤ T → γ*64*(2*U) ≤ 1/2 →
    (∑' r, γ^r * y r) ≤ 2*U := by
  intro unitTop v V y z U hB hT hsmall
  let D := 576 * ENNReal.ofReal C * V
  have htrace : (∑' r, γ^r * (D*z r)) ≤ D*T := by
    simp_rw [show ∀ r, γ^r * (D*z r) = D*(γ^r*z r) by intro r; ac_rfl]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hT
  have hhalf : (1/2 : ℝ≥0∞)*(2*U) = U := by
    rw [← mul_assoc, div_eq_mul_inv, one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hb : B + γ*(D*T) + γ*64*(2*U)^2 ≤ 2*U := by
    change U + γ*64*(2*U)^2 ≤ 2*U
    have he : γ*64*(2*U)^2 = (γ*64*(2*U))*(2*U) := by ring
    exact (add_le_add_right (he.le.trans ((mul_le_mul' hsmall le_rfl).trans_eq hhalf)) U).trans_eq
      (two_mul U).symm
  apply referenceUV_tsum_orderMass_le_of_convolution_recurrence y (fun r => D*z r)
    γ 64 B (D*T) (2*U) hB htrace hb
  intro r
  have hzero k : nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv
      unitTop unitTop h h h κ k = 0 := by
    simp [nativeUVC3TopSmoothedScalarDifferenceOrderMass, nativeUVC3TopSmoothedScalarMass,
      VectorMeasure.variation_zero]
  have H := nativeUVC3TopSmoothedScalarDifferenceOrderMass_succ_le r L width hL hw
    top unitTop h M h hh (Nat.le_succ h) hv hev C hC hbound κ hκ
  change y (r+1) ≤ D*z r + 64*((∑ k ∈ Finset.range (r+1), y k*y (r-k)) +
    ∑ k ∈ Finset.range (r+1),
      nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv unitTop unitTop h h h κ k *
        y (r-k)) at H
  simpa only [hzero, zero_mul, Finset.sum_const_zero, add_zero] using H

/-- The smoothed signed cutoff difference is controlled by the free
difference and four-source memory after summing the coupling orders. -/
theorem nativeUVC3TopSmoothedScalarDifferenceSeries_le_of_fourSourceMass
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (γ B T A A' : ℝ≥0∞) :
    let v := nativeUVTorusPotential L width hL hw
    let V := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation
    let d := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top top' h M M' κ
    let y (t : NativeUVC3TopDilation) (n : ℕ) := nativeUVC3TopSmoothedScalarDifferenceOrderMass
      L width hL hw hv t ⟨1, by norm_num⟩ h n h κ
    let z := nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top top' h M M' κ
    let U := B + γ * ((576 * ENNReal.ofReal C * V) * T)
    d 0 ≤ B → (∑' r, γ^r * z r) ≤ T →
    (∑' r, γ^r * y top' M' r) ≤ A → (∑' r, γ^r * y top M r) ≤ A' →
    γ*64*(A+A') ≤ 1/2 → (∑' r, γ^r * d r) ≤ 2*U := by
  intro v V d y z U hB hT hA hA' hsmall
  let D := 576 * ENNReal.ofReal C * V
  have htrace : (∑' r, γ^r * (D*z r)) ≤ D*T := by
    simp_rw [show ∀ r, γ^r * (D*z r) = D*(γ^r*z r) by intro r; ac_rfl]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hT
  have hhalf : (1/2 : ℝ≥0∞)*(2*U) = U := by
    rw [← mul_assoc, div_eq_mul_inv, one_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  have hb : B + γ*(D*T) + γ*64*((2*U)*A' + A*(2*U)) ≤ 2*U := by
    change U + γ*64*((2*U)*A' + A*(2*U)) ≤ 2*U
    rw [show γ*64*((2*U)*A' + A*(2*U)) = (γ*64*(A+A'))*(2*U) by ring]
    exact (add_le_add_right ((mul_le_mul' hsmall le_rfl).trans_eq hhalf) U).trans_eq (two_mul U).symm
  apply referenceUV_tsum_orderMass_difference_le_of_convolution_recurrence d (y top' M') (y top M)
    (fun r => D*z r) γ 64 B (D*T) A A' (2*U) hB htrace hA hA' hb
  intro r
  exact nativeUVC3TopSmoothedScalarDifferenceOrderMass_succ_le r L width hL hw
    top top' h M M' hh hh' hv hev C hC hbound κ hκ

/-- The compact-width free bound supplies the order-zero term of the
absolute scalar bootstrap at every lower scale. -/
theorem nativeUVC3TopSmoothedScalarOrder_zero_le_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L),
      1 ≤ L → ∀ (top : NativeUVC3TopDilation) (h M : ℕ), h ≤ M →
      ∀ (hv : Continuous (nativeUVTorusPotential L width hL (hpos hw))),
      nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL (hpos hw) hv
        top ⟨1, by norm_num⟩ h M h κ 0 ≤
        (4 * ENNReal.ofReal C) * referenceUV_uvNormScale (h : ℤ) := by
  obtain ⟨κ, C, hκ, hC, hfree⟩ := nativeUVC3TopSmoothedScalarCoefficient_free_bound K hK hpos
  refine ⟨κ, C, hκ, hC, ?_⟩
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
theorem nativeUVC3TopSmoothedScalarDifferenceOrder_zero_le_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Set.Ioi 0) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L),
      1 ≤ L → ∀ (top top' : NativeUVC3TopDilation) (h M M' : ℕ), h ≤ M → M ≤ M' →
      ∀ (hv : Continuous (nativeUVTorusPotential L width hL (hpos hw))),
      nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL (hpos hw) hv
        top top' h M M' κ 0 ≤
        (4 * ENNReal.ofReal C) * referenceUV_uvNormScale (M : ℤ) := by
  obtain ⟨κ, C, hκ, hC, hfree⟩ := nativeUVC3TopSmoothedScalarCoefficient_free_cutoff K hK hpos
  refine ⟨κ, C, hκ, hC, ?_⟩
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

/-- Both scaled inputs to the absolute bootstrap carry the same
engineering factor. The smallness test can use the scale-zero constant. -/
theorem nativeUVC3TopSmoothedScalarSeries_le_of_scaledMasses
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M+1)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (hev : ∀ z, nativeUVTorusPotential L width hL hw (-z) = nativeUVTorusPotential L width hL hw z)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (γ B T V₀ : ℝ≥0∞) :
    let unitTop : NativeUVC3TopDilation := ⟨1, by norm_num⟩
    let v := nativeUVTorusPotential L width hL hw
    let y := nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top unitTop h M h κ
    let z := nativeUVC3TopFourSourceDifferenceOrderMass L width hL hw top unitTop h M h κ
    let τ := referenceUV_uvNormScale (h : ℤ)
    let U := B + γ * ((576 * ENNReal.ofReal C * V₀) * T)
    (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation) ≤ V₀ →
    y 0 ≤ B*τ → (∑' r, γ^r*z r) ≤ T*τ → γ*64*(2*U) ≤ 1/2 →
    (∑' r, γ^r*y r) ≤ (2*U)*τ := by
  intro unitTop v y z τ U hV hB hT hsmall
  let V := ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation
  let U' := B*τ + γ*((576*ENNReal.ofReal C*V)*(T*τ))
  have hτ : τ ≤ 1 := by
    unfold τ referenceUV_uvNormScale
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (zpow_le_one_of_nonpos₀ (by norm_num) (by omega))
  have hU : U' ≤ U*τ := by
    unfold U' U
    rw [add_mul]
    exact add_le_add le_rfl ((mul_le_mul' le_rfl (mul_le_mul'
      (mul_le_mul' le_rfl hV) (le_refl (T*τ)))).trans_eq (by ring))
  have hsmall' : γ*64*(2*U') ≤ 1/2 :=
    (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hU.trans (mul_le_of_le_one_right' hτ)))).trans hsmall
  have H := nativeUVC3TopSmoothedScalarSeries_le_of_fourSourceMass L width hL hw top h M hh
    hv hev C hC hbound κ hκ γ (B*τ) (T*τ) hB hT hsmall'
  exact H.trans ((mul_le_mul' (show (2 : ℝ≥0∞) ≤ 2 from le_rfl) hU).trans_eq (mul_assoc _ _ _).symm)

end TiltedIsing.Impl.Reference
