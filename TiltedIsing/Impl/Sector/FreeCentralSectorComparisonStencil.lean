-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorCellStencil

/-! # The reciprocal stencil for centered log-product comparisons -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped Classical

noncomputable section

private theorem sum_periodStep_translate (T : RGTorusShape) (θ : Circle × Circle)
    (f : Circle × Circle → ℝ) (b : Bool) (inverse : Bool) :
    ∑ z ∈ freeSectorCharacterGrid T θ, f (freeSectorReciprocalCellPoint T z
      (if inverse then -freeSectorPeriodStep b else freeSectorPeriodStep b)) =
        ∑ z ∈ freeSectorCharacterGrid T θ, f z := by
  let a := freeSectorMomentumPoint (freeSectorReciprocalShift T (freeSectorPeriodStep b))
  have h (z : Circle × Circle) :
      z * a ∈ freeSectorCharacterGrid T θ ↔ z ∈ freeSectorCharacterGrid T θ :=
    freeSectorPeriodStep_translate_mem T θ z b
  have hinv (z : Circle × Circle) :
      z * a⁻¹ ∈ freeSectorCharacterGrid T θ ↔ z ∈ freeSectorCharacterGrid T θ := by
    have he := h (z * a⁻¹)
    simpa only [inv_mul_cancel_right] using he.symm
  have hsum (d : Circle × Circle)
      (hd : ∀ z, z * d ∈ freeSectorCharacterGrid T θ ↔ z ∈ freeSectorCharacterGrid T θ)
      (hi : ∀ z, z * d⁻¹ ∈ freeSectorCharacterGrid T θ ↔ z ∈ freeSectorCharacterGrid T θ) :
      (∑ z ∈ freeSectorCharacterGrid T θ, f (z * d)) =
        ∑ z ∈ freeSectorCharacterGrid T θ, f z := by
    apply Finset.sum_nbij' (fun z => z * d) (fun z => z * d⁻¹)
    · exact fun z hz => (hd z).2 hz
    · exact fun z hz => (hi z).2 hz
    · exact fun z _ => mul_inv_cancel_right z d
    · exact fun z _ => inv_mul_cancel_right z d
    · exact fun _ _ => rfl
  cases inverse
  · exact hsum a h hinv
  · simp only [ite_true, freeSectorReciprocalCellPoint, freeSectorReciprocalShift_neg,
      freeSectorMomentumPoint_neg]
    exact hsum a⁻¹ hinv (by simpa only [inv_inv] using h)

/-- The zero offset gives the Fourier point at the center of the cell. -/
theorem freeSectorReciprocalCellPoint_zero (T : RGTorusShape) (z : Circle × Circle) :
    freeSectorReciprocalCellPoint T z 0 = z := by
  have hs : freeSectorReciprocalShift T 0 = 0 := by
    apply Prod.ext <;> simp [freeSectorReciprocalShift, freeSectorLogWeightTilt]
  simp [freeSectorReciprocalCellPoint, hs, freeSectorMomentumPoint]

/-- The sum of the stencil over the entire character grid equals the sum of its center
values. The four translations act on the same grid for every character. -/
theorem freeSector_sum_offsetStencil (T : RGTorusShape) (θ : Circle × Circle)
    (f : Circle × Circle → ℝ) :
    (∑ z ∈ freeSectorCharacterGrid T θ,
      freeSectorOffsetStencil (f ∘ freeSectorReciprocalCellPoint T z)) =
        ∑ z ∈ freeSectorCharacterGrid T θ, f z := by
  have h₁ := sum_periodStep_translate T θ f true false
  have h₂ := sum_periodStep_translate T θ f true true
  have h₃ := sum_periodStep_translate T θ f false false
  have h₄ := sum_periodStep_translate T θ f false true
  simp only [Bool.false_eq_true, ite_false, ite_true] at h₁ h₂ h₃ h₄
  simp only [freeSectorOffsetStencil, Function.comp_apply, freeSectorReciprocalCellPoint_zero, div_eq_mul_inv,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h₁, h₂, h₃, h₄]
  ring

/-- A bounded function on the cell and the four offset samples has a bounded
stencil error. The cell bound only has to hold almost everywhere, allowing the
logarithmic comparison to use arbitrary values at its nodes. -/
theorem freeSectorOffsetStencil_sub_mean_le_of_ae (f : ℝ × ℝ → ℝ) {e : ℝ}
    (hzero : |f 0| ≤ e)
    (hpos : ∀ b, |f (freeSectorPeriodStep b)| ≤ e)
    (hneg : ∀ b, |f (-freeSectorPeriodStep b)| ≤ e)
    (hcell : ∀ᵐ u ∂((volume : Measure ℝ).prod volume).restrict freeSectorPrincipalSquare,
      |f u| ≤ e) :
    |freeSectorOffsetStencil f - freeSectorOffsetMean f| ≤ 2 * e := by
  let μ := ((volume : Measure ℝ).prod volume).restrict freeSectorPrincipalSquare
  have cellFinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp [μ, freeSectorPrincipalSquare, Measure.prod_prod, Real.volume_Ioc, ENNReal.mul_lt_top]
  have hμ : μ.real Set.univ = (2 * Real.pi) ^ 2 := by
    simp [μ, Measure.real, freeSectorPrincipalSquare, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Ioc, show Real.pi - -Real.pi = 2 * Real.pi by ring, Real.pi_pos.le, pow_two]
  have hnorm : ∀ᵐ u ∂μ, ‖f u‖ ≤ e := by simpa only [Real.norm_eq_abs] using hcell
  have hi := norm_integral_le_of_norm_le_const hnorm
  rw [hμ, Real.norm_eq_abs] at hi
  have hm : |freeSectorOffsetMean f| ≤ e := by
    rw [freeSectorOffsetMean, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2 * Real.pi) ^ 2)⁻¹)]
    exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by
      field_simp [Real.pi_pos.ne'])
  have hs : |freeSectorOffsetStencil f| ≤ e := by
    obtain ⟨h₀l, h₀u⟩ := abs_le.mp hzero
    obtain ⟨h₁l, h₁u⟩ := abs_le.mp (hpos true)
    obtain ⟨h₂l, h₂u⟩ := abs_le.mp (hneg true)
    obtain ⟨h₃l, h₃u⟩ := abs_le.mp (hpos false)
    obtain ⟨h₄l, h₄u⟩ := abs_le.mp (hneg false)
    exact abs_le.mpr ⟨by unfold freeSectorOffsetStencil; linarith,
      by unfold freeSectorOffsetStencil; linarith⟩
  exact (abs_sub _ _).trans ((add_le_add hs hm).trans_eq (by ring))

/-- The centered sum is bounded by the near-cell and far-cell stencil errors.
The grid may meet the zero set if the comparison function has been given
values there. Each cell mean uses the original area measure. -/
theorem freeSector_centeredGridSum_le_of_stencil (T : RGTorusShape)
    (θ : Circle × Circle) (f : Circle × Circle → ℝ) (U : Finset (Circle × Circle))
    (hU : U ⊆ freeSectorCharacterGrid T θ) {e B : ℝ}
    (hnear : ∀ z ∈ U,
      |freeSectorOffsetStencil (f ∘ freeSectorReciprocalCellPoint T z) -
        freeSectorOffsetMean (f ∘ freeSectorReciprocalCellPoint T z)| ≤ e)
    (hfar : (∑ z ∈ freeSectorCharacterGrid T θ \ U,
      |freeSectorOffsetStencil (f ∘ freeSectorReciprocalCellPoint T z) -
        freeSectorOffsetMean (f ∘ freeSectorReciprocalCellPoint T z)|) ≤ B) :
    |(∑ z ∈ freeSectorCharacterGrid T θ, (f z -
      freeSectorOffsetMean (f ∘ freeSectorReciprocalCellPoint T z)))| ≤ (U.card : ℝ) * e + B := by
  let g := fun z => freeSectorOffsetStencil (f ∘ freeSectorReciprocalCellPoint T z) -
    freeSectorOffsetMean (f ∘ freeSectorReciprocalCellPoint T z)
  have hs : (∑ z ∈ freeSectorCharacterGrid T θ, (f z -
      freeSectorOffsetMean (f ∘ freeSectorReciprocalCellPoint T z))) =
    ∑ z ∈ freeSectorCharacterGrid T θ, g z := by
    simp only [g, Finset.sum_sub_distrib, freeSector_sum_offsetStencil]
  have hu : (∑ z ∈ U, |g z|) ≤ (U.card : ℝ) * e := calc
    _ ≤ ∑ _z ∈ U, e := Finset.sum_le_sum hnear
    _ = _ := by simp [nsmul_eq_mul]
  rw [hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← Finset.sum_sdiff hU (f := fun z => |g z|), add_comm]
  exact add_le_add hu hfar

end

end TiltedIsing.Impl.RG

end
