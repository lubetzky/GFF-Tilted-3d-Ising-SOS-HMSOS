-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandCompression
import Mathlib.Tactic

/-! # Spatial Schur bounds on the retained chiral matrix, -/

public section

open MeasureTheory
open scoped BigOperators ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

private theorem schur_integral_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (K : X × X → ℂ) (k : X × X → ℝ≥0∞) (hk : Measurable k)
    (hK : ∀ z, ‖K z‖ₑ ≤ k z)
    (c : ℝ) (hc : 0 ≤ c)
    (hrow : ∀ x, (∫⁻ y, k (x, y) ∂μ) ≤ ENNReal.ofReal c)
    (hcol : ∀ y, (∫⁻ x, k (x, y) ∂μ) ≤ ENNReal.ofReal c)
    (f g : X → ℂ) (hf : Measurable f) (hg : Measurable g)
    (hf₂ : Integrable (fun x => ‖f x‖ ^ 2) μ)
    (hg₂ : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    ‖∫ z, f z.1 * K z * g z.2 ∂μ.prod μ‖ ≤
      c * ((∫ x, ‖f x‖ ^ 2 ∂μ) + ∫ x, ‖g x‖ ^ 2 ∂μ) / 2 := by
  let a := fun x => ENNReal.ofReal (‖f x‖ ^ 2)
  let b := fun y => ENNReal.ofReal (‖g y‖ ^ 2)
  let F := fun z : X × X => f z.1 * K z * g z.2
  have hR : (∫⁻ z, a z.1 * k z ∂μ.prod μ) ≤
      ENNReal.ofReal c * ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [lintegral_prod _ (by fun_prop), ofReal_integral_eq_lintegral_ofReal hf₂
      (Filter.Eventually.of_forall fun _ => sq_nonneg _), ← lintegral_const_mul _ (show Measurable a by fun_prop)]
    apply lintegral_mono
    intro x
    change (∫⁻ y, a x * k (x, y) ∂μ) ≤ _
    rw [lintegral_const_mul _ (show Measurable (fun y => k (x, y)) from hk.comp (by fun_prop))]
    simpa only [mul_comm (a x)] using mul_le_mul' (show a x ≤ a x from le_rfl) (hrow x)
  have hC : (∫⁻ z, b z.2 * k z ∂μ.prod μ) ≤
      ENNReal.ofReal c * ENNReal.ofReal (∫ y, ‖g y‖ ^ 2 ∂μ) := by
    rw [lintegral_prod_symm' _ (by fun_prop), ofReal_integral_eq_lintegral_ofReal hg₂
      (Filter.Eventually.of_forall fun _ => sq_nonneg _), ← lintegral_const_mul _ (show Measurable b by fun_prop)]
    apply lintegral_mono
    intro y
    change (∫⁻ x, b y * k (x, y) ∂μ) ≤ _
    rw [lintegral_const_mul _ (show Measurable (fun x => k (x, y)) from hk.comp (by fun_prop))]
    simpa only [mul_comm (b y)] using mul_le_mul' (show b y ≤ b y from le_rfl) (hcol y)
  have ha : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hb : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  by_cases hF : Integrable F (μ.prod μ)
  · have htwo : ENNReal.ofReal (2 * ∫ z, ‖F z‖ ∂μ.prod μ) ≤
        ENNReal.ofReal (c * ((∫ x, ‖f x‖ ^ 2 ∂μ) + ∫ x, ‖g x‖ ^ 2 ∂μ)) := by
      rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ofReal_integral_norm_eq_lintegral_enorm hF,
        ← lintegral_const_mul'' _ hF.enorm.aemeasurable, ENNReal.ofReal_mul hc,
        ENNReal.ofReal_add ha hb, mul_add]
      refine le_trans (lintegral_mono (g := fun z => a z.1 * k z + b z.2 * k z) ?_) ?_
      · intro z
        change ENNReal.ofReal 2 * ‖f z.1 * K z * g z.2‖ₑ ≤ a z.1 * k z + b z.2 * k z
        simp only [enorm_mul]
        rw [show ENNReal.ofReal 2 * (‖f z.1‖ₑ * ‖K z‖ₑ * ‖g z.2‖ₑ) =
          (ENNReal.ofReal 2 * ‖f z.1‖ₑ * ‖g z.2‖ₑ) * ‖K z‖ₑ by ac_rfl, ← add_mul]
        apply mul_le_mul'
        · rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
            ← ENNReal.ofReal_mul (by positivity)]
          unfold a b
          rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖f z.1‖ - ‖g z.2‖)])
        · exact hK z
      · rw [lintegral_add_left (by fun_prop : Measurable fun z : X × X => a z.1 * k z)]
        exact add_le_add hR hC
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htwo
    exact (norm_integral_le_integral_norm F).trans (by linarith)
  · rw [integral_undef hF, norm_zero]
    positivity

/-- A row and column bound for a spatial kernel also bounds its matrix
compression in the normalized retained Fourier basis. -/
theorem referenceLatticeChiralCompression_norm_le_of_schur
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (m : ι → ℤ × ℤ) (hm : Function.Injective m)
    (K : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (k : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞)
    (hk : Measurable k) (hK : ∀ z, ‖K z‖ₑ ≤ k z)
    (c : ℝ) (hc : 0 ≤ c) (R : Matrix ι ι ℂ) :
    let μ := (volume : Measure (ℝ × ℝ)).restrict
      (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
    let P := fun i => referenceLatticeChiralPhase B (m i)
    (∀ x, (∫⁻ y, k (x, y) ∂μ) ≤ ENNReal.ofReal c) →
    (∀ y, (∫⁻ x, k (x, y) ∂μ) ≤ ENNReal.ofReal c) →
    (∀ i j, Integrable (fun z => P i z.1 * K z * conj (P j z.2)) (μ.prod μ)) →
    (∀ i j, R i j =
      (∫ z, P i z.1 * K z * conj (P j z.2) ∂μ.prod μ) / (referenceLatticeVolume B : ℂ)) →
    ‖R‖ ≤ c := by
  classical
  intro μ P hrow hcol hI hR
  let V := referenceLatticeVolume B
  have hV : 0 < V := referenceLatticeVolume_pos B hB
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) R
  have hP (i : ι) : Continuous (P i) := by
    unfold P referenceLatticeChiralPhase momentumPairing
    fun_prop
  have hPn (i : ι) (x : ℝ × ℝ) : ‖P i x‖ = 1 := by
    simp [P, referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]
  let U := fun (u : EuclideanSpace ℂ ι) x => ∑ j, conj (u j) * P j x
  have hU (u : EuclideanSpace ℂ ι) : Continuous (U u) :=
    continuous_finsetSum _ fun j _ => (hP j).const_mul _
  have hU₂ (u : EuclideanSpace ℂ ι) : Integrable (fun x => ‖U u x‖ ^ 2) μ := by
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      ((ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).measure_lt_top).ne
    apply (integrable_const ((∑ j, ‖u j‖) ^ 2 : ℝ)).mono'
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact (norm_sum_le _ _).trans (by simp [hPn])
  have hParseval (u : EuclideanSpace ℂ ι) :
      (∫ x, ‖U u x‖ ^ 2 ∂μ) = V * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Complex.norm_conj] using
      referenceLatticeChiralPhase_cell_norm_sq B hB m hm (fun i => conj (u i))
  have hinner (u v : EuclideanSpace ℂ ι) :
      inner ℂ v (T u) =
        (∫ z, U v z.1 * K z * conj (U u z.2) ∂μ.prod μ) / (V : ℂ) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply', Matrix.ofLp_toEuclideanCLM, T]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, hR]
    have hExpand (z : (ℝ × ℝ) × (ℝ × ℝ)) :
        U v z.1 * K z * conj (U u z.2) =
          ∑ i, ∑ j, (conj (v i) * u j) * (P i z.1 * K z * conj (P j z.2)) := by
      simp only [U, map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul,
        Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hExpand, integral_finsetSum _
      (fun i _ => integrable_finsetSum _ fun j _ => (hI i j).const_mul _),
      integral_finsetSum _ (fun j _ => (hI _ j).const_mul _), integral_const_mul,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change _ = _
    ring
  have hUnit (u v : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      ‖inner ℂ v (T u)‖ ≤ c := by
    rw [hinner, norm_div, Complex.norm_real, Real.norm_of_nonneg hV.le, div_le_iff₀ hV]
    have hb := schur_integral_bound μ K k hk hK c hc hrow hcol (U v)
      (fun x => conj (U u x)) (hU v).measurable (hU u).star.measurable (hU₂ v)
      (by simpa only [Complex.norm_conj] using hU₂ u)
    simp only [Complex.norm_conj, hParseval, hu, hv, one_pow, mul_one] at hb
    convert hb using 1 <;> ring
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  change ‖T‖ ≤ c
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hc
  intro u hu
  by_cases ht : ‖T u‖ = 0
  · simpa [ht] using hc
  let v := ((‖T u‖⁻¹ : ℝ) : ℂ) • T u
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ ht]
  have hinnerNorm : ‖inner ℂ v (T u)‖ = ‖T u‖ := by
    rw [show v = ((‖T u‖⁻¹ : ℝ) : ℂ) • T u from rfl, inner_smul_left,
      inner_self_eq_norm_sq_to_K]
    change ‖conj ((‖T u‖⁻¹ : ℝ) : ℂ) * ((‖T u‖ : ℝ) : ℂ) ^ 2‖ = _
    rw [norm_mul, norm_pow]
    simp only [Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      Real.norm_of_nonneg (norm_nonneg _)]
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  simpa only [hinnerNorm] using hUnit u v hu hv

end TiltedIsing.Impl.RG
