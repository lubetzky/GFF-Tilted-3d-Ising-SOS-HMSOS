-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledResidual
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledLineMass
public import TiltedIsing.Impl.Reference.LabelledHistoryMass
import Mathlib.Tactic

/-! # Analytic bounds on the signed labelled placement -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters

/-- The residual integral of the actual placement uses the same bound
as its interpolated minor because the interpolation cube has volume one. -/
theorem enorm_nativeOrdinaryLabelled_markedDensity_le
    {V : Type*} [Fintype V] [LinearOrder V]
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ} (hL : 0 < L)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {q n m : ℕ} (A : GaussianOccurrenceFamily V (q+q+n)) (E : Fin n → GeneratorSpace m)
    (a : Finset (Fin (2*m))) (S : Finset (ForestPair V))
    (H : ContractionHistory q S.toList.length)
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) :
    let C := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ u v d e
    let r := ((2 : ℝ)^j)⁻¹
    let N := q - S.toList.length
    let k := (∑ i, (d (contractionResidualBlack H i)).length) +
      (∑ i, (e (contractionResidualWhite H i)).length)
    ‖referenceUV_markedDensity A id id E C a S H‖ₑ ≤
      ‖contractionCovarianceProduct C H‖ₑ *
        ENNReal.ofReal (((384/Real.pi^2)*r)^N * (2*r)^k) *
        ‖(monomialBasis m).coord a (ExteriorAlgebra.ιMulti ℂ n E)‖ₑ := by
  intro C r N k
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  have finiteCube : IsFiniteMeasure (volume.restrict I) := ⟨by simp [I, Real.volume_Icc_pi]⟩
  have hres : ‖∫ t in I, (wickResidualMatrix S A.blackVertex A.whiteVertex C t H).det‖ ≤
      ((384/Real.pi^2)*r)^N * (2*r)^k := by
    have h := norm_integral_le_of_norm_le_const (μ := volume.restrict I)
      (Filter.Eventually.of_forall fun t =>
        norm_nativeOrdinaryLabelled_residualDet_le D g j hL hz χ ψ u v d e
          S A.blackVertex A.whiteVertex t H)
    simpa [C, r, N, k, I, Real.volume_Icc_pi, Measure.real] using h
  have hsign : ‖A.wickSign‖ = 1 := by
    obtain ⟨ε, hε⟩ := A.wickSign_is_unit_sign
    rw [hε]
    exact firstTree_unitSign_norm ε
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul]
  rw [← ofReal_norm, norm_mul, norm_mul, norm_mul, norm_mul, hsign, firstTree_unitSign_norm,
    mul_one, one_mul]
  rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  simp only [ofReal_norm]
  exact mul_le_mul' (mul_le_mul' le_rfl (by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hres)) le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
