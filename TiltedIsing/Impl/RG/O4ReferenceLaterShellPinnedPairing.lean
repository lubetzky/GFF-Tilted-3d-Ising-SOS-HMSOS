-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import all TiltedIsing.Impl.RG.O4ReferenceAbsorbedSelfPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import Mathlib.Tactic

/-! # Exact restoration of a recursively pinned outgoing coefficient -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The Haar restoration of an arbitrary pinned coefficient contributes
one free translation area to a Fourier test with the joint translation
and lift character. This applies to coefficients formed by the absorbed
recursion as well as to the bare input. -/
theorem o4RestoredPinnedCoefficient_pair
    {f q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hT : Measurable T)
    (K : ℝ) (hK : ∀ x, ‖T x‖ ≤ K)
    (hInv : ∀ x t a, T (fun i => x i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign a * T x) :
    (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L μ]) =
      (L : ℂ)^2 * ∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [referenceUV_restoreCoefficient_complexPair L μ T hT K hK]
  have hs (a : (Fin f ⊕ Fin q) → ℤ × ℤ) : (referenceUV_liftSign a)^2 = 1 := by
    unfold referenceUV_liftSign
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => referenceUV_imageSign_sq (a (.inl i))
  have he (x : (Fin f ⊕ Fin q) → ℝ × ℝ) (t : ReferenceUVSquareTorus L) :
      T (referenceUV_restoreLift L (t,x)) *
        referenceUV_liftSign (referenceUV_restoreLiftImages L (t,x)) = T x := by
    let a := referenceUV_restoreLiftImages L (t,x)
    have hy : referenceUV_restoreLift L (t,x) =
        fun i => x i + referenceUV_squareCellLift L t + referenceUV_imageDisplacement L (a i) :=
      funext (referenceUV_restoreLift_apply_eq_add_image L (t,x))
    rw [hy, hInv, mul_comm (referenceUV_liftSign a) (T x), mul_assoc, ← pow_two, hs, mul_one]
  simp_rw [he, integral_const]
  have hArea : (volume : Measure (ReferenceUVSquareTorus L)).real Set.univ = L^2 := by
    rw [measureReal_def, referenceUV_squareTorus_haarArea L hL, ENNReal.toReal_ofReal (sq_nonneg L)]
  simp only [hArea, Complex.real_smul, Complex.ofReal_pow]
  exact referenceUV_pair_const_mul μ T
    (Integrable.of_bound hT.aestronglyMeasurable K (Filter.Eventually.of_forall hK)) ((L : ℂ)^2)

/-- Restore the pinned coefficient obtained by reanchoring an already
translation-covariant shell density and dividing by one Haar area.
Against the Fourier test the area cancels and the original signed
density is recovered exactly. -/
theorem o4RestoredReanchoredCoefficient_pair
    {f q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (j : Fin f ⊕ Fin q)
    (ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure ν.variation]
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hT : Measurable T)
    (K : ℝ) (hK : ∀ x, ‖T x‖ ≤ K)
    (hInv : ∀ x t a, T (fun i => x i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign a * T x) :
    let μ := ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L j ν
    (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L μ]) =
      ∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; ν] := by
  intro μ
  haveI : IsFiniteMeasure (referenceUV_wrappedCoefficientReanchor L j ν).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j ν)
  haveI : IsFiniteMeasure μ.variation := by
    unfold μ
    rw [VectorMeasure.variation_smul]
    infer_instance
  rw [o4RestoredPinnedCoefficient_pair L hL μ T hT K hK hInv]
  unfold μ
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, referenceUV_pair_real_smul_vectorMeasure,
    Complex.ofReal_inv, Complex.ofReal_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')), one_mul]
  exact o4WrappedCoefficient_pair_complex L j ν T hT K hK hInv

end TiltedIsing.Impl.RG
