-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareTopSmallFixedExponent
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopScalarOrderFixedExponent
public import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian
import Mathlib.Tactic

/-! # A common spatial weight for the transported C.3 ultraviolet estimates -/

public section

open Set MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem steinerWeight_le_of_exponent_le {I : Type*} [Fintype I] [Nonempty I]
    (L : ℝ) [Fact (0 < L)] {κ κ' : ℝ} (hκ : κ ≤ κ') (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ x ≤ referenceUV_torusSteinerWeight L κ' x := by
  classical
  let X := Finset.univ.image (fun i => referenceUV_toSquareTorus L (x i))
  have hX : X.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨_, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  change ENNReal.ofReal (referenceUV_steinerWeight κ X) ≤
    ENNReal.ofReal (referenceUV_steinerWeight κ' X)
  unfold referenceUV_steinerWeight
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hκ (by norm_num)) (referenceUV_steinerLength_nonneg X hX)))
    (sq_nonneg _))

private theorem topJointMass_le_of_exponent_le (L width : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < width) (top : NativeUVC3TopDilation) (M h : ℕ)
    {κ κ' : ℝ} (hκ : κ ≤ κ') (A : ℝ) (γ ζ : ℝ≥0∞) :
    referenceUV_uvJointMass γ ζ (nativeUVC3TopSteinerInputMass L width hL hw top M h κ A) ≤
      referenceUV_uvJointMass γ ζ (nativeUVC3TopSteinerInputMass L width hL hw top M h κ' A) := by
  unfold referenceUV_uvJointMass
  refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q =>
    ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl ?_
  unfold nativeUVC3TopSteinerInputMass
  split_ifs with hf
  · let : Nonempty (Fin f ⊕ Fin q) := ⟨Sum.inl ⟨0, by omega⟩⟩
    exact mul_le_mul' le_rfl (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      lintegral_mono (steinerWeight_le_of_exponent_le L hκ))
  · rfl

private theorem scalarSeries_le_of_exponent_le {q : ℕ} (hq : 0 < q) (L : ℝ) [Fact (0 < L)]
    {κ κ' : ℝ} (hκ : κ ≤ κ') (γ : ℝ≥0∞)
    (W : ℕ → (Fin q → Bool) → (Fin 0 → Bool × Bool) →
      VectorMeasure ((Fin 0 ⊕ Fin q) → ℝ × ℝ) ℂ) :
    referenceUV_uvScalarSeries L κ γ W ≤ referenceUV_uvScalarSeries L κ' γ W := by
  let : Nonempty (Fin 0 ⊕ Fin q) := ⟨Sum.inr ⟨0, hq⟩⟩
  exact ENNReal.tsum_le_tsum fun _ => mul_le_mul' le_rfl (Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => lintegral_mono (steinerWeight_le_of_exponent_le L hκ))

private theorem smoothedOrderMass_le_of_exponent_le (L width : ℝ) [Fact (0 < L)]
    (hL : 0 < L) (hw : 0 < width) (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) {κ κ' : ℝ} (hκ : κ ≤ κ') (r : ℕ) :
    nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top top' h M M' κ r ≤
      nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL hw hv top top' h M M' κ' r := by
  unfold nativeUVC3TopSmoothedScalarDifferenceOrderMass nativeUVC3TopSmoothedScalarMass
  apply Finset.sum_le_sum
  intro χ _
  apply lintegral_mono
  intro z
  unfold referenceUV_torusScalarEdgeWeight referenceUV_edgeWeight
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hκ (by norm_num)) (Real.sqrt_nonneg _))) (sq_nonneg _))

/-- The interior lines, transported top, and smoothed free marks admit
one spatial exponent on a compact positive width set. The top's four-mark
cap is chosen before the starting mass and the source and coupling radii. -/
theorem nativeUVC3Top_spatialBudgets_on_compact_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (κ : ℝ) (hκ : 0 < κ)
    (hshell : κ ≤ (nativeUVC3TorusShellEdgeMass_le 1 (by norm_num)).choose)
    (htf : κ ≤ (nativeUVC3TopShellEdgeMass_le false).choose)
    (htt : κ ≤ (nativeUVC3TopShellEdgeMass_le true).choose)
    (hbf : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (hbt : κ ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose) :
    ∃ C > 0, ∃ B > 0, ∃ B' > 0, ∃ K₄ : ℝ≥0∞, K₄ ≠ ⊤ ∧
      (∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
        ∀ (M : ℕ) (k : ℤ), 0 ≤ k → k ≤ M → ∀ ω,
          (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL M k ω κ z ∂volume) ≤
            ENNReal.ofReal (C * (2 : ℝ)^(-k))) ∧
      (∀ ε d : ℝ, 0 < ε → 0 < d → ∃ η > 0,
        ∀ γ ρ : ℝ, 0 ≤ γ → γ ≤ η → 0 ≤ ρ → ρ ≤ η →
        ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L),
          1 ≤ L → ∀ (top : NativeUVC3TopDilation) (M : ℕ),
          let τ := referenceUV_uvNormScale (M : ℤ)
          (τ * referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ (M : ℤ))
            (nativeUVC3TopSteinerInputMass L width hL (hpos hw) top M M κ
              (referenceUV_fermionFugacity ε (M : ℤ))) ≤ ENNReal.ofReal d) ∧
          (∀ j : Fin 4, referenceUV_uvScalarSeries L κ (ENNReal.ofReal γ) (fun r χ α =>
            nativeUVC3TopCoefficient L width hL (hpos hw) top M M r χ α (.inr j)) ≤ τ*K₄)) ∧
      ∀ (width : ℝ) (hw : width ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
        ∀ (top top' : NativeUVC3TopDilation) (h M M' : ℕ), h ≤ M → M ≤ M' →
        ∀ (hv : Continuous (nativeUVTorusPotential L width hL (hpos hw))),
        nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL (hpos hw) hv
          top ⟨1, by norm_num⟩ h M h κ 0 ≤ ENNReal.ofReal B * referenceUV_uvNormScale (h : ℤ) ∧
        nativeUVC3TopSmoothedScalarDifferenceOrderMass L width hL (hpos hw) hv
          top top' h M M' κ 0 ≤ ENNReal.ofReal B' * referenceUV_uvNormScale (M : ℤ) := by
  obtain ⟨C, _, hC, hs⟩ := (nativeUVC3TorusShellEdgeMass_le 1 (by norm_num)).choose_spec
  obtain ⟨K₄, hK₄, ht⟩ := nativeUVC3Top_smallBoundaries_on_compact_of_exponent K hK hpos κ hκ htf htt
  obtain ⟨B, hB, hb⟩ := nativeUVC3TopSmoothedScalarOrder_zero_le_on_compact_of_exponent K hK hpos κ hκ.le hbf hbt
  obtain ⟨B', hB', hd⟩ := nativeUVC3TopSmoothedScalarDifferenceOrder_zero_le_on_compact_of_exponent K hK hpos κ hκ.le hbf hbt
  refine ⟨C, hC, 4*B, by positivity, 4*B', by positivity, K₄, hK₄, ?_, ?_, ?_⟩
  · intro L _ hL hside M k hk hkM ω
    have hstop : 1 ≤ L*(2 : ℝ)^k :=
      one_le_mul_of_one_le_of_one_le hside (one_le_zpow₀ (by norm_num) hk)
    exact hs L hL M k ω κ hk hkM hstop hshell
  · intro ε d hε hd'
    obtain ⟨η,hη,H⟩ := ht ε d hε hd'
    refine ⟨η,hη,?_⟩
    intro γ ρ hγ hγη hρ hρη width hw L _ hL hside top M τ
    obtain ⟨hm,h4⟩ := H γ ρ hγ hγη hρ hρη width hw L hL hside top M
    exact ⟨(mul_le_mul' le_rfl (topJointMass_le_of_exponent_le L width hL (hpos hw)
      top M M le_rfl _ _ _)).trans hm,
      fun j => (scalarSeries_le_of_exponent_le (by decide) L le_rfl _ _).trans (h4 j)⟩
  · intro width hw L _ hL hside top top' h M M' hh hM hv
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      show ENNReal.ofReal 4 = 4 by norm_num]
    exact ⟨(smoothedOrderMass_le_of_exponent_le L width hL (hpos hw) hv top _ h M h le_rfl 0).trans
      (hb width hw L hL hside top h M hh hv),
      (smoothedOrderMass_le_of_exponent_le L width hL (hpos hw) hv top top' h M M' le_rfl 0).trans
        (hd width hw L hL hside top top' h M M' hh hM hv)⟩

end TiltedIsing.Impl.Reference
