-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralCellParseval
import Mathlib.Tactic

/-! # Fourier normalization of the variable chiral source -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace TiltedIsing.Impl.RG

/-- The periodic trigonometric polynomial with the specified normalized
transfer coefficients. The plane-wave sign is dual to the field moment. -/
noncomputable def referenceLatticeChiralSourceField
    (B : Matrix (Fin 2) (Fin 2) ℝ) (A : (ℤ × ℤ) →₀ ℂ) (x : ℝ × ℝ) : ℂ :=
  referenceLatticeChiralPhase B 0 x *
    conj (∑ p ∈ A.support, conj (A p) * referenceLatticeChiralPhase B p x)

private theorem sourcePhase_continuous (B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ) :
    Continuous (referenceLatticeChiralPhase B p) := by
  unfold referenceLatticeChiralPhase momentumPairing
  fun_prop

private theorem sourcePhase_norm (B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ) (x : ℝ × ℝ) :
    ‖referenceLatticeChiralPhase B p x‖ = 1 := by
  simp [referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]

/-- Finite Fourier sources are continuous on the physical cell and its closure. -/
theorem referenceLatticeChiralSourceField_continuous
    (B : Matrix (Fin 2) (Fin 2) ℝ) (A : (ℤ × ℤ) →₀ ℂ) :
    Continuous (referenceLatticeChiralSourceField B A) :=
  (sourcePhase_continuous B 0).mul
    (continuous_finsetSum _ fun p _ => (sourcePhase_continuous B p).const_mul _).star

/-- The normalized transfer moment recovers exactly the source coefficient. -/
theorem referenceLatticeChiralSourceField_moment
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (A : (ℤ × ℤ) →₀ ℂ) (k : ℤ × ℤ) :
    referenceLatticeChiralFieldMoment B hB (referenceLatticeChiralSourceField B A) k 0 = A k := by
  classical
  let μ : Measure (ℝ × ℝ) := volume.restrict
    (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).measure_lt_top).ne
  let P := referenceLatticeChiralPhase B
  let V := referenceLatticeVolume B
  have hV : (V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (referenceLatticeVolume_pos B hB).ne'
  have hI (p) : Integrable (fun x => A p * (P k x * conj (P p x))) μ := by
    apply (integrable_const (‖A p‖ : ℝ)).mono'
    · exact (((sourcePhase_continuous B k).mul
        (sourcePhase_continuous B p).star).const_mul (A p)).aestronglyMeasurable
    · filter_upwards with x
      simp only [norm_mul, Complex.norm_conj, P, sourcePhase_norm, one_mul, mul_one]
      simp
  have he (x) : (P k x * P (referenceLatticeInversion 0) x) *
      referenceLatticeChiralSourceField B A x =
        ∑ p ∈ A.support, A p * (P k x * conj (P p x)) := by
    have hzero : conj (P 0 x) * P 0 x = 1 := by
      rw [Complex.conj_mul']
      norm_num [P, sourcePhase_norm]
    have hc : P (referenceLatticeInversion 0) x = conj (P 0 x) :=
      (referenceLatticeChiralPhase_conj B 0 x).symm
    rw [hc]
    simp only [referenceLatticeChiralSourceField, ← show P = referenceLatticeChiralPhase B from rfl,
      map_sum, map_mul, starRingEnd_self_apply]
    rw [← mul_assoc, mul_assoc (P k x), hzero, mul_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  change (∫ x, (P k x * P (referenceLatticeInversion 0) x) *
      referenceLatticeChiralSourceField B A x ∂μ) / (V : ℂ) = _
  simp_rw [he, integral_finsetSum _ (fun p _ => hI p), integral_const_mul]
  have hf (p) : (∫ x, P k x * conj (P p x) ∂μ) = if k = p then (V : ℂ) else 0 :=
    referenceLatticeChiralPhase_cell_inner B hB k p
  simp_rw [hf, mul_ite, mul_zero]
  by_cases hk : k ∈ A.support
  · simp [Finset.sum_ite_eq, hk, hV]
  · simp [Finset.sum_ite_eq, hk, Finsupp.notMem_support_iff.mp hk]

/-- The field's physical squared (L^2) norm is at most its unnormalized
squared (H^2) norm. -/
theorem referenceLatticeChiralSourceField_integral_norm_sq_le_H2
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (A : (ℤ × ℤ) →₀ ℂ) :
    (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      ‖referenceLatticeChiralSourceField B A x‖ ^ 2) ≤ referenceLatticeSourceH2Sq B A := by
  classical
  have he (x) :
      ‖referenceLatticeChiralSourceField B A x‖ ^ 2 =
        ‖∑ p : A.support, conj (A p.val) * referenceLatticeChiralPhase B p.val x‖ ^ 2 := by
    simp only [referenceLatticeChiralSourceField, norm_mul, sourcePhase_norm, one_mul,
      Complex.norm_conj, Finset.sum_coe_sort A.support
        (fun p => conj (A p) * referenceLatticeChiralPhase B p x)]
  simp_rw [he]
  rw [referenceLatticeChiralPhase_cell_norm_sq B hB (fun p : A.support => p.val)
    Subtype.val_injective (fun p => conj (A p.val))]
  simp only [Complex.norm_conj, Finset.sum_coe_sort A.support (fun p => ‖A p‖ ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (referenceLatticeVolume_pos B hB).le
  apply Finset.sum_le_sum
  intro p _
  have hp : 1 ≤ (1 + momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (momentumNorm (referenceLatticePeriodicMomentum B p)),
      sq_nonneg (momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (sq_nonneg ‖A p‖)

end TiltedIsing.Impl.RG
