-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralWeightedShell
import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-! # Weighted spatial kernel mass for the intermediate trace estimate -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Both Hilbert–Schmidt budgets can use the same periodized weight centered
at the source box. The inverse weight times the spatial shell has a squared
kernel mass bounded by the squared source norm. -/
theorem referenceLatticeChiralShell_exists_weighted_sq_mass
    (χ : ReferenceLatticeProfile) (d : ℝ)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
      ∀ (hB : (t • S).det ≠ 0) (z : ℝ × ℝ),
        let B := t • S
        let μ := (volume : Measure (ℝ × ℝ)).restrict
          (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
        ∃ w : (ℝ × ℝ) → ℝ, Measurable w ∧ (∀ x, 0 < w x) ∧
          Integrable (fun x => w x ^ 2) μ ∧ (∫ x, w x ^ 2 ∂μ) ≤ C ∧
          ∀ (h : ℤ), 0 ≤ h → ∀ (ω : Bool) (A : (ℝ × ℝ) → ℂ),
            Measurable A → Integrable (fun y => ‖A y‖ ^ 2) μ →
            (∀ y, d < momentumNorm (z - y) → A y = 0) →
            (∫⁻ x, ∫⁻ y, ENNReal.ofReal
              (‖(w x : ℂ)⁻¹ * referenceLatticeTorusShellImageKernel χ B h ω (y - x) * A y‖ ^ 2)
                ∂μ ∂μ) ≤ ENNReal.ofReal (C * ∫ y, ‖A y‖ ^ 2 ∂μ) := by
  obtain ⟨a, C₀, ha, hC₀, hShell⟩ := referenceLatticeChiralShell_weighted_enorm_le χ d
  obtain ⟨E, hE, hbound⟩ := referenceLatticeChiralFarEnvelope_compact_le a ha K hK hdet
  obtain ⟨L, hL, hmass⟩ := referenceLatticeChiralFarEnvelope_scaled_sq_mass a ha K hK hdet
  let C := max L.toReal (C₀ ^ 2 * L.toReal)
  refine ⟨C, ENNReal.toReal_nonneg.trans (le_max_left _ _), ?_⟩
  intro S hS t ht hB z B μ
  let P := fun x => referenceLatticeChiralFarEnvelope B a (x - z)
  let w := fun x => (P x).toReal
  have hP (x : ℝ × ℝ) : P x < ⊤ := (hbound S hS t ht (x - z)).trans_lt hE
  have hPw (x : ℝ × ℝ) : ENNReal.ofReal (w x) = P x := ENNReal.ofReal_toReal (hP x).ne
  have hp (x : ℝ × ℝ) : 0 < w x := by
    apply ENNReal.toReal_pos ?_ (hP x).ne
    have hl : ENNReal.ofReal (Real.exp (-a * Real.sqrt
        (momentumNorm (-(x - z) + referenceLatticePeriodHom B (0, 0))))) ≤ P x :=
      ENNReal.le_tsum (f := fun n => ENNReal.ofReal (Real.exp (-a * Real.sqrt
        (momentumNorm (-(x - z) + referenceLatticePeriodHom B n))))) (0, 0)
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le hl |>.ne'
  have hw : Measurable w :=
    ((referenceLatticeChiralFarEnvelope_measurable B a).comp (measurable_id.sub measurable_const)).ennreal_toReal
  have hbase : (∫⁻ x, ENNReal.ofReal (w x ^ 2) ∂μ) ≤ L := by
    have he (x : ℝ × ℝ) : ENNReal.ofReal (w x ^ 2) = (P x) ^ 2 := by
      rw [ENNReal.ofReal_pow (hp x).le, hPw]
    simp_rw [he]
    simpa only [Real.sqrt_one, mul_one, one_pow, inv_one, ENNReal.ofReal_one] using
      hmass S hS t ht hB 1 le_rfl z
  have hw₂ : Integrable (fun x => w x ^ 2) μ := by
    refine ⟨(hw.pow_const 2).aestronglyMeasurable, ?_⟩
    exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg (w x))).mpr
      (hbase.trans_lt hL)
  have hbase' : (∫ x, w x ^ 2 ∂μ) ≤ L.toReal := by
    have hh := ENNReal.toReal_mono hL.ne hbase
    rw [← ofReal_integral_eq_lintegral_ofReal hw₂ (Filter.Eventually.of_forall fun x => sq_nonneg (w x)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at hh
    exact hh
  refine ⟨w, hw, hp, hw₂, hbase'.trans (le_max_left _ _), ?_⟩
  intro h hh ω A hA hA₂ hsupport
  let s : ℝ := (2 : ℝ) ^ h
  have hs : 1 ≤ s := one_le_zpow₀ (by norm_num) hh
  have hs₀ : 0 < s := by linarith
  let Q := fun x y => referenceLatticeChiralFarEnvelope B (a * Real.sqrt s) (x - y)
  let G := referenceLatticeTorusShellImageKernel χ B h ω
  have hdom (x y : ℝ × ℝ) :
      ENNReal.ofReal (‖(w x : ℂ)⁻¹ * G (y - x) * A y‖ ^ 2) ≤
        ENNReal.ofReal ((C₀ * s) ^ 2) * Q x y ^ 2 * ENNReal.ofReal (‖A y‖ ^ 2) := by
    by_cases hy : momentumNorm (z - y) ≤ d
    · have hG : ‖G (y - x)‖ₑ = ‖G (x - y)‖ₑ := by
        rw [show y - x = -(x - y) by abel]
        change ‖referenceLatticeTorusShellImageKernel χ B h ω (-(x - y))‖ₑ = _
        rw [referenceLatticeTorusShellImageKernel_neg, enorm_neg]
      have hb : ‖G (x - y)‖ₑ ≤ ENNReal.ofReal (C₀ * s) * P x * Q x y :=
        hShell B h hh ω x y z hy
      have hstep : ‖(w x : ℂ)⁻¹ * G (y - x)‖ₑ ≤ ENNReal.ofReal (C₀ * s) * Q x y := by
        rw [enorm_mul, hG]
        have hinv : ‖(w x : ℂ)⁻¹‖ₑ = ENNReal.ofReal (w x)⁻¹ := by
          rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp x)]
        rw [hinv]
        calc
          _ ≤ ENNReal.ofReal (w x)⁻¹ * (ENNReal.ofReal (C₀ * s) * P x * Q x y) := by
            gcongr
          _ = _ := by
            rw [← hPw]
            have hc : ENNReal.ofReal (w x)⁻¹ * ENNReal.ofReal (w x) = 1 := by
              rw [← ENNReal.ofReal_mul (show 0 ≤ (w x)⁻¹ by positivity),
                inv_mul_cancel₀ (hp x).ne', ENNReal.ofReal_one]
            calc
              _ = (ENNReal.ofReal (w x)⁻¹ * ENNReal.ofReal (w x)) *
                (ENNReal.ofReal (C₀ * s) * Q x y) := by ac_rfl
              _ = _ := by rw [hc, one_mul]
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, enorm_mul,
        mul_pow, ENNReal.ofReal_pow (by positivity : 0 ≤ C₀ * s),
        ENNReal.ofReal_pow (norm_nonneg (A y)), ofReal_norm]
      have hsq : ‖(w x : ℂ)⁻¹ * G (y - x)‖ₑ ^ 2 ≤
          (ENNReal.ofReal (C₀ * s) * Q x y) ^ 2 := by gcongr
      rw [mul_pow] at hsq
      gcongr
    · simp [hsupport y (lt_of_not_ge hy)]
  let H := fun x y => ENNReal.ofReal ((C₀ * s) ^ 2) * Q x y ^ 2 * ENNReal.ofReal (‖A y‖ ^ 2)
  have hQ : Measurable (Function.uncurry Q) :=
    (referenceLatticeChiralFarEnvelope_measurable B _).comp (measurable_fst.sub measurable_snd)
  have hH : Measurable (Function.uncurry H) :=
    (measurable_const.mul (hQ.pow_const 2)).mul
      (((hA.comp measurable_snd).norm.pow_const 2).ennreal_ofReal)
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, H x y ∂μ ∂μ := lintegral_mono fun x => lintegral_mono (hdom x)
    _ = ∫⁻ y, ∫⁻ x, H x y ∂μ ∂μ := lintegral_lintegral_swap hH.aemeasurable
    _ ≤ ∫⁻ y, ENNReal.ofReal (C₀ ^ 2 * L.toReal) * ENNReal.ofReal (‖A y‖ ^ 2) ∂μ := by
      apply lintegral_mono
      intro y
      change (∫⁻ x, ENNReal.ofReal ((C₀ * s) ^ 2) * Q x y ^ 2 *
        ENNReal.ofReal (‖A y‖ ^ 2) ∂μ) ≤
          ENNReal.ofReal (C₀ ^ 2 * L.toReal) * ENNReal.ofReal (‖A y‖ ^ 2)
      rw [lintegral_mul_const' _ (fun x => ENNReal.ofReal ((C₀ * s) ^ 2) * Q x y ^ 2)
        ENNReal.ofReal_ne_top, lintegral_const_mul' _ (fun x => Q x y ^ 2) ENNReal.ofReal_ne_top]
      have hl := hmass S hS t ht hB s hs y
      change (∫⁻ x, Q x y ^ 2 ∂μ) ≤ L * ENNReal.ofReal (s ^ 2)⁻¹ at hl
      calc
        _ ≤ ENNReal.ofReal ((C₀ * s) ^ 2) * (L * ENNReal.ofReal (s ^ 2)⁻¹) *
          ENNReal.ofReal (‖A y‖ ^ 2) := by gcongr
        _ = _ := by
          nth_rw 1 [← ENNReal.ofReal_toReal hL.ne]
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 2
          field_simp
    _ ≤ _ := by
      rw [lintegral_const_mul _
        ((hA.norm.pow_const 2).ennreal_ofReal),
        ← ofReal_integral_eq_lintegral_ofReal hA₂
          (Filter.Eventually.of_forall fun _ => sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg fun _ => sq_nonneg _)

end TiltedIsing.Impl.RG
