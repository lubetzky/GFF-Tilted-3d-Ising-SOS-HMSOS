-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSeriesShift
public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointLimit
public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointUniform
import Mathlib.Tactic

/-! # Finite first-order frame coefficients

The joint width-family bound supplies the zeroth coefficient needed by the
unshifted adapted coupling series in every positive even field sector.
-/

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- A positive finite prefactor turns a weighted bound into finite mass. -/
theorem referencePlanar_finiteVariation_of_weighted_bound
    {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ)
    (w : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ w x) (a B : ℝ≥0∞)
    (ha : a ≠ 0) (hat : a ≠ ⊤) (hBt : B ≠ ⊤)
    (h : a * (∫⁻ x, w x ∂μ.variation) ≤ B) : μ.variation univ ≠ ⊤ := by
  have hm : μ.variation univ ≤ ∫⁻ x, w x ∂μ.variation := by
    rw [← lintegral_one]
    exact lintegral_mono hw
  have hb : (∫⁻ x, w x ∂μ.variation) ≤ a⁻¹ * B := by
    have hh := mul_le_mul' (le_rfl (a := a⁻¹)) h
    rw [← mul_assoc, ENNReal.inv_mul_cancel ha hat, one_mul] at hh
    exact hh
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha) hBt) (hm.trans hb)

/-- At zero rescaled coupling a weighted bound on the first coefficient
suffices for absolute convergence of the adapted frame series. -/
theorem referencePlanar_adaptedSeries_zero_of_weighted_bound
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (w : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ w x) (a B : ℝ≥0∞)
    (ha : a ≠ 0) (hat : a ≠ ⊤) (hBt : B ≠ ⊤)
    (h : a * (∫⁻ x, w x ∂(μ 0).variation) ≤ B) :
    (∑' n, ((0 : ℂ)^n • μ n).variation univ) ≠ ⊤ :=
  referencePlanar_adaptedSeries_summable_zero μ
    (referencePlanar_finiteVariation_of_weighted_bound (μ 0) w hw a B ha hat hBt h)

/-- A joint bound gives finite variation of each retained width coefficient. -/
theorem referencePlanar_widthCoefficient_finite_of_jointBound
    {f : ℕ} (hf : 2 ≤ f ∧ Even f) (width : ℝ) (N r : ℕ)
    (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (α : Fin f → Bool × Bool) :
    let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
    (referencePlanar_widthCoefficient (r := r) width Fin.elim0 α 0 N j).variation univ ≠ ⊤ := by
  intro j
  letI : Nonempty (Fin f ⊕ Fin 0) := ⟨j⟩
  let a := γ^r * ENNReal.ofReal (ε⁻¹)^f
  have ha : a ≠ 0 := by
    dsimp [a]
    exact mul_ne_zero (pow_ne_zero _ hγ)
      (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))))
  have hat : a ≠ ⊤ := by dsimp [a]; finiteness
  have h := referencePlanar_widthEndpointCoefficient_weightedVariation_le_of_jointBound
    width hf N r κ ε ρ γ B hB Fin.elim0 α
  have hfield : ENNReal.ofReal ((referenceUV_fermionFugacity ε 0)^f) =
      (ENNReal.ofReal ε⁻¹)^f := by
    unfold referenceUV_fermionFugacity
    rw [zpow_zero, Real.sqrt_one, one_div, ENNReal.ofReal_pow (show 0 ≤ ε⁻¹ by positivity)]
  dsimp only at h
  simp only [pow_zero, mul_one, hfield] at h
  exact referencePlanar_finiteVariation_of_weighted_bound _ _
    (referencePlanar_steinerWeight_one_le κ hκ) a B ha hat hBt h

/-- At every positive width the zeroth term of the unshifted series has
finite variation in each retained even field sector. -/
theorem referencePlanar_widthCoefficient_first_finite
    (width ε : ℝ) (hw : 0 < width) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
      let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
      (referencePlanar_widthCoefficient (r := 1) width Fin.elim0 α 0 N j).variation univ ≠ ⊤ := by
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, hAbs, hΔ⟩ :=
    referencePlanar_widthEndpoint_jointBounds width hw ε hε hsmall
  intro f hf α N
  exact referencePlanar_widthCoefficient_finite_of_jointBound hf width N 1 κ ε ρ hκ.le hε
    (ENNReal.ofReal γ) B (ne_of_gt (ENNReal.ofReal_pos.mpr hγ)) ENNReal.ofReal_ne_top
    hB (hAbs N) α

/-- The actual unshifted width series converges absolutely at zero coupling
in every retained even sector. -/
theorem referencePlanar_widthSeries_zero_summable
    (width ε : ℝ) (hw : 0 < width) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (N : ℕ) :
    let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
    (∑' n, ((0 : ℂ)^n • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N j).variation univ) ≠ ⊤ := by
  intro j
  exact referencePlanar_adaptedSeries_summable_zero _
    (referencePlanar_widthCoefficient_first_finite width ε hw hε hsmall f hf α N)

/-- In retained even sectors, shifted-series convergence alone supplies the
unshifted frame convergence, including at zero coupling. -/
theorem referencePlanar_widthSeries_summable_of_shifted
    (width ε : ℝ) (hw : 0 < width) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (N : ℕ)
    (g : ℂ) :
    let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
    (∑' n, (g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N j).variation univ) ≠ ⊤ →
    (∑' n, (g^n • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N j).variation univ) ≠ ⊤ := by
  intro j hshift
  by_cases hg : g = 0
  · subst g
    exact referencePlanar_widthSeries_zero_summable width ε hw hε hsmall f hf α N
  · exact referencePlanar_adaptedSeries_summable_of_shifted _ g hg hshift

/-- A uniform coefficient bound supplies the shifted finite-cutoff series
on the same coupling disc. -/
theorem referencePlanar_widthSeries_shifted_of_jointBound
    (width κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (N : ℕ) (hB : referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool)
    (g : ℂ) (hg : ‖g‖ₑ * γ⁻¹ < 1) :
    let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
    (∑' n, (g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N j).variation univ) ≠ ⊤ := by
  intro j
  letI : Nonempty (Fin f ⊕ Fin 0) := ⟨j⟩
  let e := ENNReal.ofReal ε
  let t := ‖g‖ₑ * γ⁻¹
  let C (n : ℕ) := B * e^f * t^(n+1)
  have he : (ENNReal.ofReal ε⁻¹)⁻¹ = e := by
    rw [ENNReal.ofReal_inv_of_pos hε, inv_inv]
  have hsum : (∑' n, C n) ≠ ⊤ := by
    have ht : t ≠ ⊤ := ne_top_of_lt (hg.trans_le le_top)
    have H : (∑' n, C n) = B * e^f * t * ∑' n, t^n := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp [C]
      rw [pow_succ']
      ac_rfl
    rw [H]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hBt (by dsimp [e]; finiteness)) ht)
      (tsum_geometric_lt_top.mpr hg).ne
  have hterm (n : ℕ) :
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
          width Fin.elim0 α 0 N j).variation) ≤ C n := by
    have H := referencePlanar_widthEndpointCoefficient_weightedVariation_le_of_jointBound
      width hf N (n+1) κ ε ρ γ B hB Fin.elim0 α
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
    rw [VectorMeasure.variation_smul, lintegral_smul_measure]
    change ‖g^(n+1)‖ₑ * (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (referencePlanar_widthCoefficient (r := n+1) width Fin.elim0 α 0 N j).variation) ≤ C n
    refine (mul_le_mul' le_rfl hb).trans_eq ?_
    dsimp [a, C, t]
    rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ hγ)) (Or.inl (ENNReal.pow_ne_top hγt)),
      ENNReal.inv_pow, ENNReal.inv_pow, he]
    simp only [enorm_pow, mul_pow]
    ring
  exact (referenceUV_weightedCoefficient_series
    (fun n => g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N j) (referencePlanar_steinerWeight κ)
    (referencePlanar_steinerWeight_one_le κ hκ) C hsum hterm).1

/-- The unshifted finite-cutoff frame series converges on the coupling disc;
its zero-coupling case is included. -/
theorem referencePlanar_widthSeries_of_jointBound
    (width κ ε ρ : ℝ) (hw : 0 < width) (hκ : 0 ≤ κ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (N : ℕ) (hB : referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool)
    (g : ℂ) (hg : ‖g‖ₑ * γ⁻¹ < 1) :
    let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
    (∑' n, (g^n • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N j).variation univ) ≠ ⊤ := by
  exact referencePlanar_widthSeries_summable_of_shifted width ε hw hε hsmall f hf α N g
    (referencePlanar_widthSeries_shifted_of_jointBound width κ ε ρ hκ hε γ B hγ hγt hBt
      N hB f hf α g hg)

end TiltedIsing.Impl.RG
