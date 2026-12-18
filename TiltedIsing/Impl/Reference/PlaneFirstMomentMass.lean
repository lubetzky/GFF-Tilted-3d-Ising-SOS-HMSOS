-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMassMoments
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Summability of quadratic displacement moments from plane mass -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- For quadratic, zero-jet rows, finite plane-family mass controls the sum over labels of the
first displacement moments. This is the absolute majorant needed for the slope part of the local
readout. -/
theorem planeFamily_displacementMoment_summable_of_mass
    {I : Type*} [Countable I]
    (deg : I → ℕ) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
    (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (κ ρ s r : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hr : 0 < r)
    (hdeg : ∀ ℓ, deg ℓ = 2)
    (horder : ∀ ℓ, ordinaryJetOrder (dirs ℓ) = 0)
    (hmass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ s r dirs U < ⊤) :
    Summable (fun ℓ =>
      (∫⁻ x, ENNReal.ofReal
        ‖x (.inl ⟨1, by have := hdeg ℓ; omega⟩) -
          x (.inl ⟨0, by have := hdeg ℓ; omega⟩)‖ ∂(U ℓ).variation).toReal) ∧
      ∀ ℓ, ∫⁻ x, ENNReal.ofReal
        ‖x (.inl ⟨1, by have := hdeg ℓ; omega⟩) -
          x (.inl ⟨0, by have := hdeg ℓ; omega⟩)‖ ∂(U ℓ).variation < ⊤ := by
  classical
  let i₀ (ℓ : I) : Fin (deg ℓ) := ⟨0, by have := hdeg ℓ; omega⟩
  let i₁ (ℓ : I) : Fin (deg ℓ) := ⟨1, by have := hdeg ℓ; omega⟩
  let W (ℓ : I) := ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(U ℓ).variation
  let M (ℓ : I) := ∫⁻ x, ENNReal.ofReal ‖x (.inl (i₁ ℓ)) - x (.inl (i₀ ℓ))‖
    ∂(U ℓ).variation
  have hweightOne (ℓ : I) (x : (Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) :
      1 ≤ referenceUV_steinerTupleWeight κ (fun k => r • x k) := by
    letI instWeightSlots : Nonempty (Fin (deg ℓ) ⊕ Fin 0) := ⟨Sum.inl (i₀ ℓ)⟩
    have hbase := steinerWeight_one_le κ hκ (fun k => r • x k)
    change 1 ≤ ENNReal.ofReal (referenceUV_steinerTupleWeight κ (fun k => r • x k)) at hbase
    have hnonneg : 0 ≤ referenceUV_steinerTupleWeight κ (fun k => r • x k) := by
      unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight
      positivity
    rw [← ENNReal.ofReal_one] at hbase
    exact (ENNReal.ofReal_le_ofReal_iff hnonneg).mp hbase
  have hpoint (ℓ : I) (x : (Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) :
      ‖x (.inl (i₁ ℓ)) - x (.inl (i₀ ℓ))‖ ≤
        (1 + (r ^ 2)⁻¹) * referenceUV_steinerTupleWeight κ (r • x) := by
    letI instMomentSlots : Nonempty (Fin (deg ℓ) ⊕ Fin 0) := ⟨Sum.inl (i₀ ℓ)⟩
    have hpair := steinerTupleWeight_scaled_pair_sq_le κ r hκ hr x
      (Sum.inl (i₁ ℓ)) (Sum.inl (i₀ ℓ))
    have hsq : ‖x (.inl (i₁ ℓ)) - x (.inl (i₀ ℓ))‖ ^ 2 ≤
        (r ^ 2)⁻¹ * referenceUV_steinerTupleWeight κ (r • x) := by
      have hr2 : 0 < r ^ 2 := pow_pos hr 2
      calc
        _ = (r ^ 2)⁻¹ * (r ^ 2 *
            ‖x (.inl (i₁ ℓ)) - x (.inl (i₀ ℓ))‖ ^ 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hpair (inv_nonneg.mpr hr2.le)
    have hnonneg := norm_nonneg (x (.inl (i₁ ℓ)) - x (.inl (i₀ ℓ)))
    have hone := hweightOne ℓ x
    calc
      _ ≤ 1 + ‖x (.inl (i₁ ℓ)) - x (.inl (i₀ ℓ))‖ ^ 2 := by nlinarith
      _ ≤ 1 + (r ^ 2)⁻¹ * referenceUV_steinerTupleWeight κ (r • x) := by
        exact add_le_add le_rfl hsq
      _ ≤ referenceUV_steinerTupleWeight κ (r • x) +
          (r ^ 2)⁻¹ * referenceUV_steinerTupleWeight κ (r • x) := by
        exact add_le_add hone le_rfl
      _ = _ := by ring
  have hrow (ℓ : I) : M ℓ ≤ ENNReal.ofReal (1 + (r ^ 2)⁻¹) * W ℓ := by
    have hC : 0 ≤ 1 + (r ^ 2)⁻¹ := by positivity
    haveI instRowSlots : Nonempty (Fin (deg ℓ) ⊕ Fin 0) := ⟨Sum.inl (i₀ ℓ)⟩
    have hWm : Measurable (fun x : (Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ =>
        referencePlanar_steinerWeight κ (r • x)) :=
      (referencePlanar_steinerWeight_measurable κ).comp (by fun_prop)
    have hpointE (x : (Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) :
        ENNReal.ofReal ‖x (.inl (i₁ ℓ)) - x (.inl (i₀ ℓ))‖ ≤
          ENNReal.ofReal (1 + (r ^ 2)⁻¹) *
            referencePlanar_steinerWeight κ (r • x) := by
      rw [referencePlanar_steinerWeight, ← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (hpoint ℓ x)
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (1 + (r ^ 2)⁻¹) *
          referencePlanar_steinerWeight κ (r • x) ∂(U ℓ).variation :=
        lintegral_mono hpointE
      _ = _ := by rw [lintegral_const_mul _ hWm]
  have hcoeff (ℓ : I) :
      ρ ^ deg ℓ * (Real.sqrt s) ^ deg ℓ *
          s ^ (ordinaryJetOrder (dirs ℓ) + 0) / s ^ 2 = ρ ^ 2 / s := by
    have hρpow : ρ ^ deg ℓ = ρ ^ 2 := by rw [hdeg ℓ]
    have hspow : (Real.sqrt s) ^ deg ℓ = (Real.sqrt s) ^ 2 := by rw [hdeg ℓ]
    have hOrderPow : s ^ (ordinaryJetOrder (dirs ℓ) + 0) = 1 := by
      rw [horder ℓ]
      simp
    calc
      _ = ρ ^ 2 * (Real.sqrt s) ^ 2 * 1 / s ^ 2 := by rw [hρpow, hspow, hOrderPow]
      _ = ρ ^ 2 / s := by rw [Real.sq_sqrt hs.le]; field_simp
  have hmassEq : nativeJetPlaneFamilyMass (m := 0) deg κ ρ s r dirs U =
      ENNReal.ofReal (ρ ^ 2 / s) * (∑' ℓ, W ℓ) := by
    unfold nativeJetPlaneFamilyMass W
    simp_rw [hcoeff]
    rw [ENNReal.tsum_mul_left]
  have hcoefPos : 0 < ρ ^ 2 / s := div_pos (pow_pos hρ 2) hs
  have hWeightFinite : (∑' ℓ, W ℓ) < ⊤ := by
    have hprod := hmassEq ▸ hmass
    have hne : ENNReal.ofReal (ρ ^ 2 / s) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hcoefPos
    apply lt_top_iff_ne_top.mpr
    intro htop
    rw [htop, ENNReal.mul_top hne] at hprod
    exact (lt_irrefl ⊤) hprod
  have hmomentFinite : (∑' ℓ, M ℓ) < ⊤ := by
    have hle : (∑' ℓ, M ℓ) ≤
        ENNReal.ofReal (1 + (r ^ 2)⁻¹) * (∑' ℓ, W ℓ) := by
      calc
        _ ≤ ∑' ℓ, ENNReal.ofReal (1 + (r ^ 2)⁻¹) * W ℓ :=
          ENNReal.tsum_le_tsum hrow
        _ = _ := ENNReal.tsum_mul_left
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWeightFinite)
  have hsum := ENNReal.summable_toReal hmomentFinite.ne
  constructor
  · simpa only [M] using hsum
  · intro ℓ
    have hWrow : W ℓ ≤ ∑' k, W k := ENNReal.le_tsum ℓ
    have hWrowTop : W ℓ < ⊤ := hWrow.trans_lt hWeightFinite
    have hMrowTop : M ℓ < ⊤ :=
      (hrow ℓ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWrowTop)
    simpa only [M] using hMrowTop

end TiltedIsing.Impl.Reference.Packet7R1
