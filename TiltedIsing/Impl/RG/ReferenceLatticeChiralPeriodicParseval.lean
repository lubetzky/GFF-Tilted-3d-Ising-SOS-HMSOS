-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralSourceField
import Mathlib.Tactic

/-! # Parseval for the periodically weighted Fourier polynomials -/

public section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace TiltedIsing.Impl.RG

/-- The periodic plane wave at a transfer is the quotient of the two
half-shifted waves at the corresponding difference of mode labels. -/
theorem referenceLatticeChiralDifferencePhase_neg_eq
    (B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ) (x : ℝ × ℝ) :
    referenceLatticeDifferencePhase B (-x) p =
      referenceLatticeChiralPhase B 0 x * conj (referenceLatticeChiralPhase B p x) := by
  unfold referenceLatticeDifferencePhase referenceLatticeChiralPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  simp only [momentumPairing, referenceLatticeModeMomentum, referenceLatticePeriodicMomentum,
    referenceDensityModeCoordinate, referenceLatticeMatrixApply, Prod.fst_neg, Prod.snd_neg,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
  push_cast
  ring

/-- The physical source is the finite Fourier sum in positive periodic waves. -/
theorem referenceLatticeChiralSourceField_eq_periodic_sum
    (B : Matrix (Fin 2) (Fin 2) ℝ) (A : (ℤ × ℤ) →₀ ℂ) (x : ℝ × ℝ) :
    referenceLatticeChiralSourceField B A x =
      ∑ p ∈ A.support, A p * referenceLatticeDifferencePhase B (-x) p := by
  simp only [referenceLatticeChiralSourceField, map_sum, map_mul, starRingEnd_self_apply,
    Finset.mul_sum, referenceLatticeChiralDifferencePhase_neg_eq]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- The periodic Fourier normalization is preserved when each source
coefficient is multiplied by any prescribed frequency weight. -/
theorem referenceLatticeChiralFourierSum_integral_norm_sq
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (s : Finset (ℤ × ℤ)) (a : (ℤ × ℤ) → ℂ) :
    (∫ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB),
      ‖∑ p ∈ s, a p * referenceLatticeDifferencePhase B (-x) p‖ ^ 2) =
        referenceLatticeVolume B * ∑ p ∈ s, ‖a p‖ ^ 2 := by
  let P := referenceLatticeChiralPhase B
  have hp (x : ℝ × ℝ) : ‖P 0 x‖ = 1 := by
    simp [P, referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]
  have he (x : ℝ × ℝ) :
      ‖∑ p ∈ s, a p * referenceLatticeDifferencePhase B (-x) p‖ ^ 2 =
        ‖∑ p : s, conj (a p.val) * P p.val x‖ ^ 2 := by
    have hsum : (∑ p ∈ s, a p * referenceLatticeDifferencePhase B (-x) p) =
        P 0 x * conj (∑ p : s, conj (a p.val) * P p.val x) := by
      rw [Finset.sum_coe_sort s (fun p => conj (a p) * P p x)]
      simp only [map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum,
        referenceLatticeChiralDifferencePhase_neg_eq]
      apply Finset.sum_congr rfl
      intro p _
      change a p * (P 0 x * conj (P p x)) = _
      ring
    rw [hsum, norm_mul, hp, one_mul, Complex.norm_conj]
  simp_rw [he]
  rw [referenceLatticeChiralPhase_cell_norm_sq B hB (fun p : s => p.val)
    Subtype.val_injective (fun p => conj (a p.val))]
  simp only [Complex.norm_conj, Finset.sum_coe_sort s (fun p => ‖a p‖ ^ 2)]

end TiltedIsing.Impl.RG
