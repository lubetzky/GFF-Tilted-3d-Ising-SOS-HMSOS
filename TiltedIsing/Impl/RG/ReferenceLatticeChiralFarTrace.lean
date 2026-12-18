-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralFarEnvelopeBounds
import Mathlib.Tactic

/-! # The contribution of separated position pairs to the signed quadratic trace -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem lintegral_kernel_mul_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] (K : X × X → ℝ≥0∞) (f : X → ℝ≥0∞)
    (hK : Measurable K) (hf : Measurable f) (D : ℝ≥0∞)
    (hrow : ∀ x, (∫⁻ y, K (x, y) ∂μ) ≤ D)
    (hcol : ∀ y, (∫⁻ x, K (x, y) ∂μ) ≤ D) :
    (∫⁻ z, K z * f z.1 * f z.2 ∂μ.prod μ) ≤ (D + D) * ∫⁻ x, f x ^ 2 ∂μ := by
  have hf₁ : Measurable (fun z : X × X => K z * f z.1 ^ 2) :=
    hK.mul ((hf.comp measurable_fst).pow_const _)
  have hf₂ : Measurable (fun z : X × X => K z * f z.2 ^ 2) :=
    hK.mul ((hf.comp measurable_snd).pow_const _)
  have h₁ : (∫⁻ z, K z * f z.1 ^ 2 ∂μ.prod μ) ≤ D * ∫⁻ x, f x ^ 2 ∂μ := by
    rw [lintegral_prod _ hf₁.aemeasurable, ← lintegral_const_mul _ (hf.pow_const _)]
    apply lintegral_mono
    intro x
    dsimp only
    have hx : Measurable (fun y => K (x,y)) := hK.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hx]
    exact mul_le_mul (hrow x) le_rfl (by positivity) (by positivity)
  have h₂ : (∫⁻ z, K z * f z.2 ^ 2 ∂μ.prod μ) ≤ D * ∫⁻ y, f y ^ 2 ∂μ := by
    rw [lintegral_prod_symm _ hf₂.aemeasurable, ← lintegral_const_mul _ (hf.pow_const _)]
    apply lintegral_mono
    intro y
    dsimp only
    have hy : Measurable (fun x => K (x,y)) := hK.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const _ hy]
    exact mul_le_mul (hcol y) le_rfl (by positivity) (by positivity)
  calc
    _ ≤ ∫⁻ z, K z * f z.1 ^ 2 + K z * f z.2 ^ 2 ∂μ.prod μ := by
      apply lintegral_mono
      intro z
      dsimp only
      rw [mul_assoc, ← mul_add]
      refine mul_le_mul le_rfl ?_ (by positivity) (by positivity)
      rcases le_total (f z.1) (f z.2) with h | h
      · exact (mul_le_mul h le_rfl (by positivity) (by positivity)).trans (by simp only [pow_two]; exact le_add_left le_rfl)
      · exact (mul_le_mul le_rfl h (by positivity) (by positivity)).trans (by simp only [pow_two]; exact le_add_right le_rfl)
    _ ≤ _ := by
      rw [lintegral_add_left hf₁, add_mul]
      exact add_le_add h₁ h₂

/-- The far spatial pairs in the quadratic trace cost a uniform multiple of
the squared cell mass of the absolute localized field sum. This uses the
ordinary Lebesgue measure on the physical cell. -/
theorem referenceLatticeChiralBandMatrix_compact_far_trace_sum_le
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ S ∈ K, S.det ≠ 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
      let B := t • S
      ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (n : ℕ) (M : Fin n → ℕ)
        (A : Fin n → (ℝ × ℝ) → ℂ) (far : Fin n → Finset (Fin n)),
      let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
      (∀ i, Measurable (A i)) → (∀ i, IntegrableOn (A i) D) →
      (∀ i j, j ∈ far i → ∀ x y, A i y ≠ 0 → A j x ≠ 0 →
        ∀ m : ℤ × ℤ, 1 ≤ momentumNorm (-(y - x) + referenceLatticePeriodHom B m)) →
      (∑ i, ∑ j ∈ far i,
        ‖(referenceLatticeChiralBandMatrix χ B hB N ω (M i)
              (fun p => referenceLatticeChiralFieldMoment B hB (A i) p 0) *
            referenceLatticeChiralBandMatrix χ B hB N ω (M j)
              (fun p => referenceLatticeChiralFieldMoment B hB (A j) p 0)).trace‖ₑ) ≤
        C * ∫⁻ x in D, (∑ i, ‖A i x‖ₑ) ^ 2 := by
  classical
  obtain ⟨a, c, ha, hc, hbound⟩ := referenceLatticeChiralBandKernel_far_enorm_le χ
  obtain ⟨L, hL, hmass⟩ := referenceLatticeChiralFarEnvelope_compact_sq_mass a ha K hK hdet
  let cE := ENNReal.ofReal c
  refine ⟨cE ^ 2 * (L + L), ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.add_lt_top.mpr ⟨hL, hL⟩), ?_⟩
  intro S hS t ht B hB N ω n M A far D hA hAi hfar
  let μ : Measure (ℝ × ℝ) := volume.restrict D
  let E := fun z : (ℝ × ℝ) × (ℝ × ℝ) => referenceLatticeChiralFarEnvelope B a (z.2 - z.1) ^ 2
  let f := fun x => ∑ i, ‖A i x‖ₑ
  let F := fun (i j : Fin n) (z : (ℝ × ℝ) × (ℝ × ℝ)) =>
    cE ^ 2 * E z * ‖A j z.1‖ₑ * ‖A i z.2‖ₑ
  have hE : Measurable E := ((referenceLatticeChiralFarEnvelope_measurable B a).comp
    (measurable_snd.sub measurable_fst)).pow_const _
  have hF (i j) : Measurable (F i j) :=
    ((measurable_const.mul hE).mul ((hA j).enorm.comp measurable_fst)).mul
      ((hA i).enorm.comp measurable_snd)
  have hrow (x) : (∫⁻ y, E (x,y) ∂μ) ≤ L := hmass S hS t ht hB x
  have hcol (y) : (∫⁻ x, E (x,y) ∂μ) ≤ L := by
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (hmass S hS t ht hB y)
    dsimp only [E]
    rw [← neg_sub x y, referenceLatticeChiralFarEnvelope_neg]
  have hcoef (m : ℕ) :
      ENNReal.ofReal (c * (2 : ℝ) ^ (-(m : ℤ))) ≤ cE := by
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left ?_ hc.le).trans_eq (mul_one c)
    exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hpair (i j) (hj : j ∈ far i) :
      ‖(referenceLatticeChiralBandMatrix χ B hB N ω (M i)
            (fun p => referenceLatticeChiralFieldMoment B hB (A i) p 0) *
          referenceLatticeChiralBandMatrix χ B hB N ω (M j)
            (fun p => referenceLatticeChiralFieldMoment B hB (A j) p 0)).trace‖ₑ ≤
        ∫⁻ z, F i j z ∂μ.prod μ := by
    rw [referenceLatticeChiralBandMatrix_trace_mul_eq_integral χ B hB N ω _
      _ _ _ (hAi i) (hAi j)]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
    by_cases hi : A i z.2 = 0
    · simp [hi]
    by_cases hj' : A j z.1 = 0
    · simp [hj']
    have hK₁ := (hbound B N (M i) ω (z.2 - z.1) (hfar i j hj z.1 z.2 hi hj')).trans
      (mul_le_mul (hcoef (M i)) le_rfl (by positivity) (by positivity))
    have hK₂ := (hbound B N (M j) ω (z.2 - z.1) (hfar i j hj z.1 z.2 hi hj')).trans
      (mul_le_mul (hcoef (M j)) le_rfl (by positivity) (by positivity))
    rw [← neg_sub z.2 z.1, referenceLatticeChiralBandKernel_neg]
    simp only [enorm_mul, enorm_neg]
    calc
      _ ≤ (cE * referenceLatticeChiralFarEnvelope B a (z.2 - z.1) * ‖A i z.2‖ₑ) *
          (cE * referenceLatticeChiralFarEnvelope B a (z.2 - z.1) * ‖A j z.1‖ₑ) :=
        mul_le_mul (mul_le_mul hK₁ le_rfl (by positivity) (by positivity))
          (mul_le_mul hK₂ le_rfl (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = F i j z := by simp only [F, E, pow_two]; ac_rfl
  have hsum (z) : (∑ i, ∑ j ∈ far i, F i j z) ≤ cE ^ 2 * (E z * f z.1 * f z.2) := by
    calc
      _ ≤ ∑ i, ∑ j, F i j z := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := by
        simp only [F, f, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        ac_rfl
  have hf : Measurable f := Finset.measurable_sum _ fun i _ => (hA i).enorm
  calc
    _ ≤ ∑ i, ∑ j ∈ far i, ∫⁻ z, F i j z ∂μ.prod μ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => hpair i j hj
    _ = ∫⁻ z, ∑ i, ∑ j ∈ far i, F i j z ∂μ.prod μ := by
      rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ fun j _ => hF i j)]
      exact Finset.sum_congr rfl fun i _ => (lintegral_finsetSum _ fun j _ => hF i j).symm
    _ ≤ ∫⁻ z, cE ^ 2 * (E z * f z.1 * f z.2) ∂μ.prod μ := lintegral_mono hsum
    _ ≤ _ := by
      have hEF : Measurable (fun z => E z * f z.1 * f z.2) :=
        (hE.mul (hf.comp measurable_fst)).mul (hf.comp measurable_snd)
      rw [lintegral_const_mul _ hEF, mul_assoc]
      exact mul_le_mul le_rfl (lintegral_kernel_mul_le E f hE hf L hrow hcol)
        (by positivity) (by positivity)

end TiltedIsing.Impl.RG
