-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantCellGeometry
public import TiltedIsing.Impl.Transfer.DeletedDeterminantCellAverage
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic

/-! # Unit-area coordinates for integration on centered reciprocal cells -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory Set
open scoped ENNReal

/-- The real reciprocal cell map, as a continuous linear map. -/
@[expose] noncomputable def rgCenteredReciprocalCLM (B : RGPeriodBasis) :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ⟨rgCenteredReciprocalLinear B, (rgCenteredReciprocalLinear B).continuous_of_finiteDimensional⟩

private theorem rgCenteredCellCoordinates_closure :
    closure rgCenteredCellCoordinates = rgClosedUnitCell := by
  unfold rgCenteredCellCoordinates rgClosedUnitCell
  rw [closure_prod_eq, closure_Ico (by norm_num)]

/-- The bounded-shape diameter applies to the closed cell as well. -/
theorem rgCenteredReciprocalCLM_norm_le (T : RGTorusShape) {H : ℝ}
    (hshape : rgTorusShapeNorm T ≤ H) {e : ℝ × ℝ} (he : e ∈ rgClosedUnitCell) :
    ‖rgCenteredReciprocalCLM T.basis e‖ ≤ 2*Real.pi*H / (T.scale : ℝ) := by
  rw [← rgCenteredCellCoordinates_closure] at he
  exact closure_minimal (fun _ h => rgCenteredReciprocalLinear_norm_le T hshape h)
    (isClosed_le (rgCenteredReciprocalCLM T.basis).continuous.norm continuous_const) he

private theorem rgCenteredCellCoordinates_restrict :
    (volume : Measure (ℝ × ℝ)).restrict rgCenteredCellCoordinates =
      volume.restrict rgClosedUnitCell := by
  unfold rgCenteredCellCoordinates rgClosedUnitCell
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ico_ae_eq_Icc]

private theorem rgCenteredReciprocalCLM_det_abs (B : RGPeriodBasis) :
    |(rgCenteredReciprocalCLM B).det| = (2*Real.pi)^2 / (rgPeriodBasisVolume B : ℝ) := by
  have h := rgCenteredReciprocalCell_volume B
  rw [Measure.addHaar_image_linearMap] at h
  have hvol : volume rgCenteredCellCoordinates = 1 := by
    unfold rgCenteredCellCoordinates
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    norm_num
  rw [hvol, mul_one] at h
  have hV : 0 < (rgPeriodBasisVolume B : ℝ) := by exact_mod_cast rgPeriodBasisVolume_pos B
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (by positivity)).mp h

/-- The average over a centered reciprocal cell is the integral on the unit
square after the linear substitution. The determinant has exactly the Haar
cell area, including the chosen normalization (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgIntegral_centeredFourierCell_eq_unitAverage
    (T : RGTorusShape) {H : ℝ} (hshape : rgTorusShapeNorm T ≤ H)
    (hN : 2*H < (T.scale : ℝ)) (z : ℝ × ℝ)
    (f : FourierTorus → ℝ) (hf : Measurable f) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    (∫ k in rgCenteredFourierCell T.basis (rgFourierProjection z), f k) =
      ((2*Real.pi)^2 / (rgTorusVolume T : ℝ)) *
        (∫ e in rgClosedUnitCell, f (rgFourierProjection (z + rgCenteredReciprocalCLM T.basis e))) := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  let A := rgCenteredReciprocalCLM T.basis
  let g := fun x => z + A x
  have hV : 0 < (rgTorusVolume T : ℝ) := by exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hdet : |A.det| = (2*Real.pi)^2 / (rgTorusVolume T : ℝ) :=
    rgCenteredReciprocalCLM_det_abs T.basis
  have hdet₀ : A.det ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdet
    exact (ne_of_gt (by positivity : 0 < (2*Real.pi)^2 / (rgTorusVolume T : ℝ))) hdet.symm
  have hAinj : Function.Injective A :=
    LinearMap.ker_eq_bot.mp (not_ne_iff.mp
      (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hdet₀))
  have hder (e : ℝ × ℝ) : HasFDerivAt g A e :=
    (A.hasFDerivAt.const_add z)
  rw [rgIntegral_centeredFourierCell_eq_realLift_of_shape T hshape hN z f hf]
  change (∫ x in g '' rgCenteredCellCoordinates, f (rgFourierProjection x)) = _
  have hS : MeasurableSet rgCenteredCellCoordinates := measurableSet_Ico.prod measurableSet_Ico
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS (fun e _ => (hder e).hasFDerivWithinAt)
    (fun a _ b _ hab => hAinj (add_left_cancel hab)) (fun x => f (rgFourierProjection x)),
    hdet, integral_smul, rgCenteredCellCoordinates_restrict]
  rfl

end TiltedIsing.Impl.Transfer
end
