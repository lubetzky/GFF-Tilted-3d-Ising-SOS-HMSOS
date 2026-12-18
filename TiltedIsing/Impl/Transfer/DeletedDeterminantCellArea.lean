-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantCenteredCells
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Euclidean area of the centered reciprocal cells -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory

/-- The matrix `2π B⁻ᵀ` of the centered reciprocal displacement. -/
@[expose] noncomputable def rgReciprocalCellMatrix (B : RGPeriodBasis) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![2*Real.pi*B.i₁₁, 2*Real.pi*B.i₂₁], ![2*Real.pi*B.i₁₂, 2*Real.pi*B.i₂₂]]

/-- The real linear map from centered coordinates to a reciprocal cell
before projection to the Fourier torus. -/
@[expose] noncomputable def rgCenteredReciprocalLinear (B : RGPeriodBasis) :
    (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (rgReciprocalCellMatrix B).toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)

private theorem rgCenteredReciprocalLinear_apply (B : RGPeriodBasis) (e : ℝ × ℝ) :
    rgCenteredReciprocalLinear B e =
      (B.i₁₁*(2*Real.pi*e.1) + B.i₂₁*(2*Real.pi*e.2),
        B.i₁₂*(2*Real.pi*e.1) + B.i₂₂*(2*Real.pi*e.2)) := by
  unfold rgCenteredReciprocalLinear
  rw [Matrix.toLin_apply]
  simp only [Fin.sum_univ_two, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, Matrix.mulVec, dotProduct, rgReciprocalCellMatrix]
  apply Prod.ext
  all_goals simp <;> ring

/-- Projection of the Euclidean cell displacement gives the displacement
in the centered-cell tiling (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgCenteredReciprocalLinear_coe (B : RGPeriodBasis) (e : ℝ × ℝ) :
    let v := rgCenteredReciprocalLinear B e
    ((v.1 : AddCircle (2*Real.pi)), (v.2 : AddCircle (2*Real.pi))) =
      rgCenteredCellDisplacement B e := by
  dsimp only
  rw [rgCenteredReciprocalLinear_apply]
  unfold rgCenteredCellDisplacement rgMomentumPoint
  simp

private theorem rgCenteredReciprocalLinear_abs_det (B : RGPeriodBasis) :
    |LinearMap.det (rgCenteredReciprocalLinear B)| =
      (2 * Real.pi)^2 / (rgPeriodBasisVolume B : ℝ) := by
  let z : ℤ := B.a*B.d-B.b*B.c
  let δ : ℝ := z
  have hδ : |δ| = (rgPeriodBasisVolume B : ℝ) := by
    change |(z : ℝ)| = (z.natAbs : ℝ)
    rcases Int.natAbs_eq z with h | h
    · have hz : (0:ℝ) ≤ (z:ℝ) := by exact_mod_cast (show (0:ℤ) ≤ z by omega)
      rw [abs_of_nonneg hz]
      simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : ℝ)) h
    · have hz : (z:ℝ) ≤ 0 := by exact_mod_cast (show z ≤ (0:ℤ) by omega)
      rw [abs_of_nonpos hz]
      have he : (z : ℝ) = -(z.natAbs : ℝ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun t : ℤ => (t : ℝ)) h
      rw [he,neg_neg]
  have hδ₀ : δ ≠ 0 := by
    intro h
    rw [h,abs_zero] at hδ
    have hp : 0 < (rgPeriodBasisVolume B : ℝ) := by exact_mod_cast rgPeriodBasisVolume_pos B
    linarith
  obtain ⟨hm₁,_,hm₂,_⟩ := rgPeriodBasis_det_mul_inv B
  have hunit : δ * (B.i₁₁*B.i₂₂ - B.i₂₁*B.i₁₂) = 1 := by
    have hm₁' : δ * B.i₁₁ = (B.d : ℝ) := hm₁
    have hm₂' : δ * B.i₂₁ = -(B.c : ℝ) := hm₂
    calc
      _ = (δ*B.i₁₁)*B.i₂₂ - (δ*B.i₂₁)*B.i₁₂ := by ring
      _ = _ := by rw [hm₁',hm₂']; linarith [B.left₂₂]
  have hinv : B.i₁₁*B.i₂₂ - B.i₂₁*B.i₁₂ = δ⁻¹ := by
    apply mul_left_cancel₀ hδ₀
    rw [hunit,mul_inv_cancel₀ hδ₀]
  unfold rgCenteredReciprocalLinear
  rw [LinearMap.det_toLin,Matrix.det_fin_two]
  have hdet : (rgReciprocalCellMatrix B) 0 0 * (rgReciprocalCellMatrix B) 1 1 -
      (rgReciprocalCellMatrix B) 0 1 * (rgReciprocalCellMatrix B) 1 0 =
        (2*Real.pi)^2 * (B.i₁₁*B.i₂₂ - B.i₂₁*B.i₁₂) := by
    simp [rgReciprocalCellMatrix]
    ring
  rw [hdet,hinv,abs_mul,abs_of_nonneg (sq_nonneg _),abs_inv,hδ,div_eq_mul_inv]

/-- Statement for the cell area in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`].
On the real lift the reciprocal cell is the image of the half-open
unit square by `2π B⁻ᵀ`. Its Lebesgue area is `(2π)^2 / V`
with `V = |det B|`. This is the Euclidean area used in the
centered-cell quadrature. -/
theorem rgCenteredReciprocalCell_volume (B : RGPeriodBasis) :
    volume (rgCenteredReciprocalLinear B '' rgCenteredCellCoordinates) =
      ENNReal.ofReal ((2*Real.pi)^2 / (rgPeriodBasisVolume B : ℝ)) := by
  rw [Measure.addHaar_image_linearMap,rgCenteredReciprocalLinear_abs_det]
  have hvol : volume rgCenteredCellCoordinates = 1 := by
    unfold rgCenteredCellCoordinates
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    norm_num
  rw [hvol,mul_one]

end TiltedIsing.Impl.Transfer
