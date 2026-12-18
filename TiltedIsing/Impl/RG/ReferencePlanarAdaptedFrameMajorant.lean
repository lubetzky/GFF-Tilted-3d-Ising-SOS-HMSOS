-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedWidthFrameLimit
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameFinite
import Mathlib.Tactic

/-! # Uniform order majorant for the width-frame series -/

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The joint bound gives a summable, cutoff-independent majorant for the
values of the shifted coefficient series in each retained sector. -/
theorem referencePlanar_widthFrame_majorant_of_jointBound
    (width κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool)
    (g : ℂ) (hg : ‖g‖ₑ * γ⁻¹ < 1) :
    ∃ b : ℕ → ℝ≥0∞, (∑' n, b n) ≠ ⊤ ∧ ∀ N n S,
      ‖(g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
        width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) S‖ₑ ≤ b n := by
  let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
  letI : Nonempty (Fin f ⊕ Fin 0) := ⟨j⟩
  let e := ENNReal.ofReal ε
  let t := ‖g‖ₑ * γ⁻¹
  let b (n : ℕ) := B * e^f * t^(n+1)
  have he : (ENNReal.ofReal ε⁻¹)⁻¹ = e := by
    rw [ENNReal.ofReal_inv_of_pos hε, inv_inv]
  have hsum : (∑' n, b n) ≠ ⊤ := by
    have ht : t ≠ ⊤ := ne_top_of_lt (hg.trans_le le_top)
    have H : (∑' n, b n) = B * e^f * t * ∑' n, t^n := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp [b]
      rw [pow_succ']
      ac_rfl
    rw [H]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hBt (by dsimp [e]; finiteness)) ht)
      (tsum_geometric_lt_top.mpr hg).ne
  refine ⟨b, hsum, ?_⟩
  intro N n S
  have H := referencePlanar_widthEndpointCoefficient_weightedVariation_le_of_jointBound
    width hf N (n+1) κ ε ρ γ B (hB N) Fin.elim0 α
  have hfield : ENNReal.ofReal ((referenceUV_fermionFugacity ε 0)^f) =
      (ENNReal.ofReal ε⁻¹)^f := by
    unfold referenceUV_fermionFugacity
    rw [zpow_zero, Real.sqrt_one, one_div, ENNReal.ofReal_pow (show 0 ≤ ε⁻¹ by positivity)]
  dsimp only at H
  simp only [pow_zero, mul_one, hfield] at H
  let a := γ^(n+1) * (ENNReal.ofReal ε⁻¹)^f
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ hγ)
    (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))))
  have hat : a ≠ ⊤ := by dsimp [a]; finiteness
  have hb := mul_le_mul' (le_rfl (a := a⁻¹)) H
  rw [← mul_assoc, ENNReal.inv_mul_cancel ha hat, one_mul] at hb
  have hw : (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
        width Fin.elim0 α 0 N j).variation) ≤ b n := by
    rw [VectorMeasure.variation_smul, lintegral_smul_measure]
    change ‖g^(n+1)‖ₑ * (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (referencePlanar_widthCoefficient (r := n+1) width Fin.elim0 α 0 N j).variation) ≤ b n
    refine (mul_le_mul' le_rfl hb).trans_eq ?_
    dsimp [a, b, t]
    rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ hγ)) (Or.inl (ENNReal.pow_ne_top hγt)),
      ENNReal.inv_pow, ENNReal.inv_pow, he]
    simp only [enorm_pow, mul_pow]
    ring
  have hj : j = Sum.inl ⟨0, by omega⟩ := finSumFinEquiv_symm_apply_castAdd ⟨0, by omega⟩
  rw [hj] at hw
  have hm : (g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ ≤
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂(g^(n+1) •
        referencePlanar_widthCoefficient (r := n+1) width Fin.elim0 α 0 N
          (Sum.inl ⟨0, by omega⟩)).variation := by
    rw [← lintegral_one]
    exact lintegral_mono (referencePlanar_steinerWeight_one_le κ hκ)
  exact (VectorMeasure.enorm_measure_le_variation _ S).trans
    ((measure_mono (subset_univ S)).trans (hm.trans hw))

/-- The uniform joint estimate discharges the majorant in the nonzero
coupling endpoint limit. -/
theorem referencePlanar_widthFrameLimit_of_jointBound
    (width κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool)
    (g : ℂ) (hg0 : g ≠ 0) (hg : ‖g‖ₑ * γ⁻¹ < 1)
    (μ : ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hu : ∀ N, (∑' n, (g^n • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤)
    (hs : ∀ N, (∑' n, (g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤)
    (he : (∑' n, (g^(n+1) • μ n).variation univ) ≠ ⊤)
    (hlim : ∀ n N,
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ n -
        referencePlanar_widthCoefficient (r := n+1) width Fin.elim0 α 0 N
          (Sum.inl ⟨0, by omega⟩)).variation) ≤
      (2*B*((ENNReal.ofReal ε)^f*(γ⁻¹)^(n+1)))*(3/4 : ℝ≥0∞)^N*
        (1-3/4 : ℝ≥0∞)⁻¹) :
    ∀ S, MeasurableSet S → Filter.Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => g^n • referencePlanar_widthCoefficient (r := n+1)
          width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu N) S) Filter.atTop
      (nhds ((g⁻¹ • referenceUV_sumCoefficients (fun n => g^(n+1) • μ n) he) S)) := by
  obtain ⟨b, hb, hbound⟩ := referencePlanar_widthFrame_majorant_of_jointBound
    width κ ε ρ hκ hε γ B hγ hγt hBt hB f hf α g hg
  exact referencePlanar_widthFrameLimit_of_endpoint_estimates width κ ε hκ f hf α g hg0
    μ hu hs he b hb hbound γ B hγ hBt hlim

end TiltedIsing.Impl.RG
