-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceGraphSampling
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-! # Adapted symmetries of the position-space reference moments -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

local notation "Plane" => ReferenceSamplingPlane

/-- The inverse transpose is the action on positions dual to a change
of external frequency. It preserves the signed Fourier pairing. -/
@[expose] noncomputable def referenceDualPosition (T : Plane ≃L[ℝ] Plane) : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.ofLinearMap T.symm.toLinearMap.adjoint T.toLinearMap.adjoint
    (by rw [← LinearMap.adjoint_comp, show T.toLinearMap ∘ₗ T.symm.toLinearMap = .id from
      LinearMap.ext T.apply_symm_apply, LinearMap.adjoint_id])
    (by rw [← LinearMap.adjoint_comp, show T.symm.toLinearMap ∘ₗ T.toLinearMap = .id from
      LinearMap.ext T.symm_apply_apply, LinearMap.adjoint_id])
    ).toContinuousLinearEquiv

/-- Simultaneously transporting position and frequency leaves their
duality pairing unchanged. -/
theorem referenceDualPosition_inner (T : Plane ≃L[ℝ] Plane) (x p : Plane) :
    ⟪referenceDualPosition T x, T p⟫ = ⟪x, p⟫ := by
  change ⟪T.symm.toLinearMap.adjoint x, T p⟫ = _
  rw [LinearMap.adjoint_inner_left]
  exact congrArg (fun q => ⟪x, q⟫) (T.symm_apply_apply p)

private theorem referenceLinearMap_det_adjoint (F : Plane →ₗ[ℝ] Plane) :
    F.adjoint.det = F.det := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]

private theorem referenceMeasurePreserving_of_abs_det_eq_one
    (T : Plane ≃L[ℝ] Plane) (h : |T.toLinearMap.det| = 1) : MeasurePreserving T := by
  refine ⟨T.continuous.measurable, ?_⟩
  have hn : T.toLinearMap.det ≠ 0 := fun hz => by simp [hz] at h
  change Measure.map T.toLinearMap volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, abs_inv, h, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- Conjugating an isometry into physical momentum coordinates
preserves Lebesgue measure, as does the dual action on positions. -/
theorem referenceAdapted_isometry_measurePreserving
    (A : Plane ≃L[ℝ] Plane) (R : Plane ≃ₗᵢ[ℝ] Plane) :
    let T := (A.trans R.toContinuousLinearEquiv).trans A.symm
    MeasurePreserving T ∧ MeasurePreserving (referenceDualPosition T) := by
  intro T
  have hT : T.toLinearMap.det = R.toLinearEquiv.toLinearMap.det :=
    LinearMap.det_conj _ A.symm.toLinearEquiv
  have hR : |R.toLinearEquiv.toLinearMap.det| = 1 := by
    let F := R.toLinearEquiv.toLinearMap
    have h := congrArg (LinearMap.det : (Plane →ₗ[ℝ] Plane) → ℝ)
      R.toLinearIsometry.adjoint_comp_self'
    rw [LinearMap.det_comp, referenceLinearMap_det_adjoint, LinearMap.det_id] at h
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]
    change F.det * F.det = 1 at h
    simpa [F, pow_two] using h
  have habs : |T.toLinearMap.det| = 1 := (congrArg abs hT).trans hR
  refine ⟨referenceMeasurePreserving_of_abs_det_eq_one T habs,
    referenceMeasurePreserving_of_abs_det_eq_one (referenceDualPosition T) ?_⟩
  change |T.symm.toLinearMap.adjoint.det| = 1
  rw [referenceLinearMap_det_adjoint, show T.symm.toLinearMap.det = T.toLinearMap.det⁻¹
    from LinearEquiv.det_coe_symm T.toLinearEquiv, abs_inv, habs, inv_one]

/-- Under the adapted change of variables a propagator phase in
frequency space is the same phase in position space, with the dual
argument (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem referenceFourierInv_dualPosition_of_phase
    (T : Plane ≃L[ℝ] Plane) (hT : MeasurePreserving T)
    (f g : Plane → ℂ) (a : ℂ) (hfg : ∀ p, g (T p) = a * f p) (x : Plane) :
    𝓕⁻ g (referenceDualPosition T x) = a * 𝓕⁻ f x := by
  rw [Real.fourierInv_eq', Real.fourierInv_eq', ← integral_const_mul]
  let e := T.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e := hT
  rw [← he.integral_comp' (fun p =>
    Complex.exp (↑(2 * Real.pi * ⟪p, referenceDualPosition T x⟫) * Complex.I) • g p)]
  apply integral_congr_ae
  filter_upwards with p
  change Complex.exp (↑(2 * Real.pi * ⟪T p, referenceDualPosition T x⟫) * Complex.I) •
    g (T p) = _
  rw [real_inner_comm (referenceDualPosition T x) (T p), referenceDualPosition_inner, real_inner_comm p x, hfg,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The same transformation preserves every external Taylor weight.
In particular it preserves the signed white-leg spatial moment used
in the quadratic readout (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem referenceVertexJetWeight_dualPosition (T : Plane ≃L[ℝ] Plane)
    (jets : List Plane) (x : Plane) :
    referenceVertexJetWeight (jets.map T) (referenceDualPosition T x) =
      referenceVertexJetWeight jets x := by
  unfold referenceVertexJetWeight
  simp only [List.map_map, Function.comp_def, referenceDualPosition_inner]

end TiltedIsing.Impl.RG
