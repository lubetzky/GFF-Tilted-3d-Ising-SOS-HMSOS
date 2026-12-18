-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralCellBessel
import TiltedIsing.Impl.RG.ReferenceLatticeChiralBandTrace
import TiltedIsing.Impl.RG.ReferenceLatticeChiralFarTrace
import Mathlib.Tactic

/-! # The near/far decomposition of the signed quadratic trace, -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The signed quadratic trace of the localized remainder is bounded by the
sum of the spatial (L^2) masses and the squared mass of the absolute field
sum. For a disjoint restriction of a single field the two budgets coincide. -/
theorem referenceLatticeChiralBandMatrix_compact_trace_sq_le_of_localized
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ S ∈ K, S.det ≠ 0)
    (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S ∈ K, ∀ t : ℝ, 1 ≤ t →
      let B := t • S
      ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (n : ℕ) (M : Fin n → ℕ)
        (A : Fin n → (ℝ × ℝ) → ℂ) (near : Fin n → Finset (Fin n)),
      let μ := (volume : Measure (ℝ × ℝ)).restrict
        (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
      let R := ∑ i, referenceLatticeChiralBandMatrix χ B hB N ω (M i : ℤ)
        (fun p => referenceLatticeChiralFieldMoment B hB (A i) p 0)
      (∀ i, Measurable (A i)) → (∀ i, Integrable (A i) μ) →
      (∀ i, Integrable (fun x => ‖A i x‖ ^ 2) μ) →
      Integrable (fun x => (∑ i, ‖A i x‖) ^ 2) μ →
      (∀ i j, j ∈ near i ↔ i ∈ near j) → (∀ i, (near i).card ≤ d) →
      (∀ i j, j ∉ near i → ∀ x y, A i y ≠ 0 → A j x ≠ 0 →
        ∀ m : ℤ × ℤ, 1 ≤ momentumNorm (-(y - x) + referenceLatticePeriodHom B m)) →
      ‖(R ^ 2).trace‖ ≤ C * ((∑ i, ∫ x, ‖A i x‖ ^ 2 ∂μ) +
        ∫ x, (∑ i, ‖A i x‖) ^ 2 ∂μ) := by
  classical
  obtain ⟨C₁, hC₁, hn⟩ :=
    referenceLatticeChiralBandMatrix_compact_near_trace_sum_le χ K hK hdet hvol
  obtain ⟨C₂, hC₂, hf⟩ := referenceLatticeChiralBandMatrix_compact_far_trace_sum_le χ K hK hdet
  refine ⟨C₁ * (d : ℝ) + C₂.toReal, by positivity, ?_⟩
  intro S hS t ht B hB N ω n M A near μ R hA hAI hAI₂ hsumI hsym hdegree hsep
  let D := referenceLatticeCarrierDifferenceSet (referenceLatticeDatum χ B hB N)
  let a := fun i p => referenceLatticeChiralFieldMoment B hB (A i) p 0
  let T := fun i => referenceLatticeChiralBandMatrix χ B hB N ω (M i : ℤ) (a i)
  let far := fun i => Finset.univ \ near i
  let P := fun i j => (T i * T j).trace
  let E₁ := ∑ i, ∫ x, ‖A i x‖ ^ 2 ∂μ
  let E₂ := ∫ x, (∑ i, ‖A i x‖) ^ 2 ∂μ
  have hE₁ : 0 ≤ E₁ := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hE₂ : 0 ≤ E₂ := integral_nonneg fun _ => sq_nonneg _
  have hb : referenceLatticeVolume B * (∑ i, ∑ p ∈ D, ‖a i p‖ ^ 2) ≤ E₁ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      referenceLatticeChiralFieldMoment_bessel B hB (A i) D (hAI i) (hAI₂ i)
  have hnear : (∑ i, ∑ j ∈ near i, ‖P i j‖) ≤ C₁ * (d : ℝ) * E₁ := by
    have hh := hn S hS t (by linarith) hB N ω n d (fun i => (M i : ℤ)) a near hsym hdegree
    change _ ≤ C₁ * referenceLatticeVolume B * (d : ℝ) * _ at hh
    exact hh.trans (by
      rw [mul_right_comm C₁, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (by positivity))
  have hfar : (∑ i, ∑ j ∈ far i, ‖P i j‖) ≤ C₂.toReal * E₂ := by
    have hh := hf S hS t ht hB N ω n M A far hA hAI
      (fun i j hj => hsep i j (Finset.mem_sdiff.mp hj).2)
    change (∑ i, ∑ j ∈ far i, ‖P i j‖ₑ) ≤ C₂ * ∫⁻ x, (∑ i, ‖A i x‖ₑ) ^ 2 ∂μ at hh
    have hcast (x) :
        ENNReal.ofReal ((∑ i, ‖A i x‖) ^ 2) = (∑ i, ‖A i x‖ₑ) ^ 2 := by
      rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ => norm_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      simp only [ofReal_norm]
    simp_rw [← hcast] at hh
    rw [← ofReal_integral_eq_lintegral_ofReal hsumI (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      ← ENNReal.ofReal_toReal hC₂.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hh
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hE₂)).mp
    simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ofReal_norm] using hh
  have hsplit (i : Fin n) : (∑ j, ‖P i j‖) =
      (∑ j ∈ far i, ‖P i j‖) + ∑ j ∈ near i, ‖P i j‖ :=
    (Finset.sum_sdiff (Finset.subset_univ (near i))).symm
  change ‖((∑ i, T i) ^ 2).trace‖ ≤ _
  rw [pow_two, Finset.sum_mul, Matrix.trace_sum]
  simp_rw [Finset.mul_sum, Matrix.trace_sum]
  calc
    _ ≤ ∑ i, ∑ j, ‖P i j‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ C₂.toReal * E₂ + C₁ * (d : ℝ) * E₁ := by
      simp_rw [hsplit, Finset.sum_add_distrib]
      exact add_le_add hfar hnear
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC₁ (Nat.cast_nonneg d)) hE₂,
      mul_nonneg (show 0 ≤ C₂.toReal from ENNReal.toReal_nonneg) hE₁]

end TiltedIsing.Impl.RG
