-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralCellParseval
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Fourier Bessel inequality for the local fields, -/

public section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace TiltedIsing.Impl.RG

/-- A finite set of normalized transfer moments has squared Fourier mass
at most the cell's spatial squared norm divided by the physical area. -/
theorem referenceLatticeChiralFieldMoment_bessel
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (A : (ℝ × ℝ) → ℂ) (s : Finset (ℤ × ℤ)) :
    let μ := (volume : Measure (ℝ × ℝ)).restrict
      (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
    Integrable A μ → Integrable (fun x => ‖A x‖ ^ 2) μ →
    referenceLatticeVolume B * ∑ p ∈ s, ‖referenceLatticeChiralFieldMoment B hB A p 0‖ ^ 2 ≤
      ∫ x, ‖A x‖ ^ 2 ∂μ := by
  classical
  intro μ hA hA₂
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).measure_lt_top).ne
  let V := referenceLatticeVolume B
  have hV : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (referenceLatticeVolume_pos B hB).ne'
  let P := referenceLatticeChiralPhase B
  let a := fun p => referenceLatticeChiralFieldMoment B hB A p 0
  let U := fun x => ∑ p ∈ s, conj (a p) * P p x
  let F := fun x => conj (P 0 x) * A x
  have hP (k : ℤ × ℤ) : Continuous (P k) := by
    unfold P referenceLatticeChiralPhase momentumPairing
    fun_prop
  have hPn (k : ℤ × ℤ) (x : ℝ × ℝ) : ‖P k x‖ = 1 := by
    simp [P, referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]
  have hU : Continuous U := continuous_finsetSum _ fun p _ => (hP p).const_mul _
  have hUn (x : ℝ × ℝ) : ‖U x‖ ≤ ∑ p ∈ s, ‖a p‖ :=
    (norm_sum_le _ _).trans (by simp [hPn])
  have hFn (x : ℝ × ℝ) : ‖F x‖ = ‖A x‖ := by simp [F, hPn]
  have hF : Integrable F μ :=
    hA.bdd_mul (c := 1) ((hP 0).star.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by simp [hPn])
  have hU₂ : Integrable (fun x => ‖U x‖ ^ 2) μ := by
    apply (integrable_const ((∑ p ∈ s, ‖a p‖) ^ 2 : ℝ)).mono'
    · fun_prop
    · filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hUn x) _
  have hCross : Integrable (fun x => U x * F x) μ :=
    hF.bdd_mul hU.aestronglyMeasurable (Filter.Eventually.of_forall hUn)
  have hc (p : ℤ × ℤ) : Integrable (fun x => (conj (a p) * P p x) * F x) μ :=
    hF.bdd_mul (c := ‖a p‖) ((hP p).const_mul _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp [hPn])
  have hterm (p : ℤ × ℤ) :
      (∫ x, (conj (a p) * P p x) * F x ∂μ) = (V : ℂ) * (‖a p‖ ^ 2 : ℝ) := by
    simp only [mul_assoc, integral_const_mul]
    have he : (∫ x, P p x * F x ∂μ) = (V : ℂ) * a p := by
      simp only [F, P, ← mul_assoc, referenceLatticeChiralPhase_conj]
      change _ = (V : ℂ) * ((_ : ℂ) / (V : ℂ))
      exact (mul_div_cancel₀ _ hV).symm
    rw [he, ← mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]
  have hCrossInt :
      (∫ x, U x * F x ∂μ) = (V : ℂ) * ∑ p ∈ s, (‖a p‖ ^ 2 : ℝ) := by
    simp_rw [U, Finset.sum_mul]
    rw [integral_finsetSum _ (fun p _ => hc p), Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => hterm p
  have hParseval : (∫ x, ‖U x‖ ^ 2 ∂μ) = V * ∑ p ∈ s, ‖a p‖ ^ 2 := by
    have h := referenceLatticeChiralPhase_cell_norm_sq B hB
      (fun p : s => p.val) Subtype.val_injective (fun p => conj (a p.val))
    change (∫ x, ‖∑ p : s, conj (a p.val) * P p.val x‖ ^ 2 ∂μ) =
      V * ∑ p : s, ‖conj (a p.val)‖ ^ 2 at h
    have he (x : ℝ × ℝ) : (∑ p : s, conj (a p.val) * P p.val x) = U x :=
      Finset.sum_coe_sort s (fun p => conj (a p) * P p x)
    simp_rw [he, Complex.norm_conj, Finset.sum_coe_sort s (fun p => ‖a p‖ ^ 2)] at h
    exact h
  have hp (x : ℝ × ℝ) :
      2 * (U x * F x).re ≤ ‖U x‖ ^ 2 + ‖A x‖ ^ 2 := by
    have h := sq_nonneg ‖U x - conj (F x)‖
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, ← hFn x] at h ⊢
    nlinarith
  have hl : Integrable (fun x => 2 * (U x * F x).re) μ := hCross.re.const_mul _
  have hi := integral_mono hl (hU₂.add hA₂) hp
  have hre : (∫ x, (U x * F x).re ∂μ) = (∫ x, U x * F x ∂μ).re :=
    integral_re (𝕜 := ℂ) hCross
  rw [integral_const_mul, hre, hCrossInt] at hi
  change 2 * ((V : ℂ) * ↑(∑ p ∈ s, ‖a p‖ ^ 2)).re ≤
    (∫ x, ‖U x‖ ^ 2 + ‖A x‖ ^ 2 ∂μ) at hi
  rw [integral_add hU₂ hA₂, hParseval] at hi
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hi
  linarith

end TiltedIsing.Impl.RG
