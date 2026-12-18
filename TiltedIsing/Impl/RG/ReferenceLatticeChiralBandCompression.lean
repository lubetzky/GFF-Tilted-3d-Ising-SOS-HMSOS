-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralCellParseval
import Mathlib.Tactic

/-! # Compression of the spatial high-band kernel to the retained modes -/

public section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace TiltedIsing.Impl.RG

/-- In the normalized retained basis, an entry of a high band equals the
spatial matrix element with one inverse area from the two basis functions. -/
theorem referenceLatticeChiralBandMatrix_apply_eq_cell_integral
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (M : ℤ)
    (A : (ℝ × ℝ) → ℂ)
    (hA : IntegrableOn A (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)))
    (i j : Fin (Fintype.card (ReferenceLatticeRetainedMode χ B hB N))) :
    let e := referenceLatticeModeEnumeration χ B hB N
    let μ := (volume : Measure (ℝ × ℝ)).restrict
      (ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB))
    referenceLatticeChiralBandMatrix χ B hB N ω M
        (fun p => referenceLatticeChiralFieldMoment B hB A p 0) i j =
      (∫ z, referenceLatticeChiralPhase B (e i).1 z.1 *
        (referenceLatticeChiralBandKernel χ B N M ω (z.2 - z.1) * A z.2) *
          conj (referenceLatticeChiralPhase B (e j).1 z.2) ∂μ.prod μ) /
        (referenceLatticeVolume B : ℂ) := by
  classical
  intro e μ
  let g := fun k => referenceLatticeMixedCutoffPropagator χ B M N ω (e k).1
  let p := fun k => referenceLatticeChiralPhase B (e k).1
  let V : ℂ := referenceLatticeVolume B
  have hV : V ≠ 0 := Complex.ofReal_ne_zero.mpr (referenceLatticeVolume_pos B hB).ne'
  let X := fun k x => p i x * conj (p k x)
  let Y := fun k y => p k y * conj (p j y) * A y
  have hP (k) : Continuous (p k) := by
    unfold p referenceLatticeChiralPhase momentumPairing
    fun_prop
  have hp (k) (x : ℝ × ℝ) : ‖p k x‖ = 1 := by
    simp [p, referenceLatticeChiralPhase, Complex.norm_exp, Complex.mul_re]
  have hX (k) : Integrable (X k) μ := by
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      ((ZSpan.fundamentalDomain_isBounded (referenceLatticePeriodBasis B hB)).measure_lt_top).ne
    apply (integrable_const (1 : ℝ)).mono'
    · exact ((hP i).mul (hP k).star).aestronglyMeasurable
    · filter_upwards with x
      simp [X, hp]
  have hY (k) : Integrable (Y k) μ :=
    hA.bdd_mul (c := 1) (((hP k).mul (hP j).star).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by simp [hp])
  have hsplit (z : (ℝ × ℝ) × (ℝ × ℝ)) :
      p i z.1 * (referenceLatticeChiralBandKernel χ B N M ω (z.2 - z.1) * A z.2) *
        conj (p j z.2) = ∑ k, (g k / V) * (X k z.1 * Y k z.2) := by
    rw [referenceLatticeChiralBandKernel_eq_fourier χ B hB N]
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [e, p, X, Y, g, V, referenceLatticeChiralPhase_sub,
      ← referenceLatticeChiralPhase_conj]
    ring
  change _ = (∫ z, p i z.1 * (referenceLatticeChiralBandKernel χ B N M ω
    (z.2 - z.1) * A z.2) * conj (p j z.2) ∂μ.prod μ) / V
  simp_rw [hsplit]
  rw [integral_finsetSum _ (fun k _ => ((hX k).mul_prod (hY k)).const_mul _)]
  have hs (k) : (∫ z, (g k / V) * (X k z.1 * Y k z.2) ∂μ.prod μ) =
      if k = i then g i * (∫ y, Y i y ∂μ) else 0 := by
    rw [integral_const_mul, integral_prod_mul]
    have hx : (∫ x, X k x ∂μ) = if k = i then V else 0 := by
      have heq : (e i).1 = (e k).1 ↔ k = i :=
        ⟨fun h => (e.injective (Subtype.ext h)).symm, fun h => by rw [h]⟩
      exact (referenceLatticeChiralPhase_cell_inner B hB (e i).1 (e k).1).trans (by simp only [heq, V])
    rw [hx]
    split_ifs with h
    · subst k
      field_simp
    · simp
  simp_rw [hs]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold referenceLatticeChiralBandMatrix
  change g i * referenceLatticeChiralFieldMoment B hB A ((e i).1 - (e j).1) 0 = _
  rw [← referenceLatticeChiralFieldMoment_eq_difference B hB A (e i).1 (e j).1]
  rw [referenceLatticeChiralFieldMoment]
  simp_rw [← referenceLatticeChiralPhase_conj]
  change g i * ((∫ y, Y i y ∂μ) / V) = (g i * (∫ y, Y i y ∂μ)) / V
  rw [mul_div_assoc]

end TiltedIsing.Impl.RG
