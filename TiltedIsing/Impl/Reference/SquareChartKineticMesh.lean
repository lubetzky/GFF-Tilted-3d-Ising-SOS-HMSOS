-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVKineticWrap
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import Mathlib.Tactic

/-! # Finite square-chart kinetic mesh and signed local slope -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The antiperiodic kinetic mesh of a bare quadratic row can be read
before wrapping, while its Taylor slope uses the signed wrapped row.
The error is bounded by the second absolute moment of that same wrapped
row, at the square-chart period `T`. -/
theorem norm_nativeSquareKineticMesh_sub_wrappedSlope_le
    (T : ℝ) [Fact (0 < T)]
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let sep (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
    let ν := (referenceUV_wrappedCoefficientReanchor T (.inl 0) μ).map sep
    ‖twoPointFourierMeshTwo T (μ.map sep) - twoPointFourierFirstMomentTwo ν‖ ≤
      (6 * Real.pi / T) * ∫ x, ‖x‖^2 ∂ν.variation := by
  intro sep ν
  have hT : 0 < T := Fact.out
  let B := ContinuousLinearMap.mul ℝ ℂ
  let phase (n : ℤ × ℤ) := twoPointFourierPhase (adaptedMode T n)
  let linear (x : ℝ × ℝ) := Complex.I * (x.2 : ℂ)
  let mesh := (T / (4 * Real.pi)) •
    (phase (0, 0) - phase (0, -1) + phase (-1, 0) - phase (-1, -1))
  let wrapped := referenceUV_wrappedCoefficientReanchor T (.inl 0) μ
  letI : IsFiniteMeasure wrapped.variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le T (.inl 0) μ)
  letI : IsFiniteMeasure ν.variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  let wrap := referenceUV_wrapReanchor T (.inl 0 : Fin 2 ⊕ Fin 0)
  have hsep : Measurable sep := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hwrap : Measurable wrap := referenceUV_wrapReanchor_measurable T _
  have hvar : ν.variation ≤ μ.variation.map (sep ∘ wrap) := by
    refine VectorMeasure.variation_map_le.trans ?_
    rw [← Measure.map_map hsep hwrap]
    exact Measure.map_mono (referenceUV_wrappedCoefficientReanchor_variation_le T _ μ) hsep
  have hwrapBound (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) (i : Fin 2 ⊕ Fin 0) :
      ‖wrap x i‖ ≤ T/2 := by
    have h := referenceUV_squareCellLift_mem_closedBall T
      (referenceUV_relativeTorusPositions T (.inl 0) x i)
    simpa only [wrap, referenceUV_wrapReanchor, Function.comp_apply, Metric.mem_closedBall,
      dist_zero_right] using h
  have hMoment : Integrable (fun x : ℝ × ℝ => ‖x‖^2) ν.variation := by
    refine ((integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      (hsep.comp hwrap).aemeasurable).2 ?_).mono_measure hvar
    refine Integrable.of_bound ((continuous_norm.pow 2).measurable.comp
      (hsep.comp hwrap)).aestronglyMeasurable (T^2) (ae_of_all _ fun x => ?_)
    change ‖‖wrap x (.inl 1) - wrap x (.inl 0)‖^2‖ ≤ T^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans ((add_le_add (hwrapBound x (.inl 1))
      (hwrapBound x (.inl 0))).trans_eq (add_halves T))
  have hWrap (n : ℤ × ℤ) : twoPointFourier (μ.map sep) (adaptedMode T n) =
      twoPointFourier ν (adaptedMode T n) :=
    (wrappedTwoPointFourier_eq_pinned T hT n (.inl 0) μ).symm
  have hPhase (n : ℤ × ℤ) : Continuous (phase n) := by
    unfold phase twoPointFourierPhase dot
    fun_prop
  have hPhaseInt (n : ℤ × ℤ) : ν.Integrable (phase n) :=
    Integrable.of_bound (hPhase n).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      simp [phase, twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  have hLinear : Continuous linear := by unfold linear; fun_prop
  have hLinearInt : ν.Integrable linear := by
    refine ((integrable_const (1 : ℝ)).add hMoment).mono' hLinear.aestronglyMeasurable ?_
    apply ae_of_all
    intro x
    simp only [linear, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Pi.add_apply]
    exact (norm_snd_le x).trans (by nlinarith [sq_nonneg (‖x‖ - 1)])
  have hSum := ((hPhaseInt (0, 0)).sub (hPhaseInt (0, -1))).add (hPhaseInt (-1, 0))
  have hMesh := (hSum.sub (hPhaseInt (-1, -1))).smul (T / (4 * Real.pi))
  have hRead : (∫ᵛ x, (mesh - linear) x ∂[B; ν]) =
      twoPointFourierMeshTwo T (μ.map sep) - twoPointFourierFirstMomentTwo ν := by
    rw [VectorMeasure.integral_sub hMesh hLinearInt]
    rw [VectorMeasure.integral_smul, VectorMeasure.integral_sub hSum (hPhaseInt (-1, -1)),
      VectorMeasure.integral_add ((hPhaseInt (0, 0)).sub (hPhaseInt (0, -1))) (hPhaseInt (-1, 0)),
      VectorMeasure.integral_sub (hPhaseInt (0, 0)) (hPhaseInt (0, -1))]
    unfold twoPointFourierMeshTwo
    simp only [hWrap]
    rfl
  have hBound (x : ℝ × ℝ) : ‖(mesh - linear) x‖ ≤ (6 * Real.pi / T) * ‖x‖^2 :=
    norm_fourModeTwo_sub_linear_le hT x
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℂ
  rw [← hRead]
  calc
    _ ≤ ‖B‖ * ∫ x, ‖(mesh - linear) x‖ ∂ν.variation :=
      VectorMeasure.norm_integral_le_integral_norm
    _ ≤ ∫ x, ‖(mesh - linear) x‖ ∂ν.variation :=
      mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) hB
    _ ≤ ∫ x, (6 * Real.pi / T) * ‖x‖^2 ∂ν.variation :=
      integral_mono (hMesh.sub hLinearInt).norm (hMoment.const_mul _) hBound
    _ = _ := integral_const_mul _ _

end TiltedIsing.Impl.Reference.Packet7R1
