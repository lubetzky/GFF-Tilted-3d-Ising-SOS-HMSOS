-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVKineticWrap
import all TiltedIsing.Impl.Reference.GMT20UVFourierMesh
import Mathlib.Tactic

/-! # Passing the C.3 kinetic mesh through the signed measure limit -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

private theorem firstMoment_integrable_of_secondMoment (μ : VectorMeasure (ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation]
    (h : Integrable (fun x : ℝ × ℝ => ‖x‖^2) μ.variation) :
    μ.Integrable (fun x : ℝ × ℝ => Complex.I * (x.2 : ℂ)) := by
  have hc : Continuous (fun x : ℝ × ℝ => Complex.I * (x.2 : ℂ)) := by fun_prop
  refine ((integrable_const (1 : ℝ)).add h).mono' hc.aestronglyMeasurable ?_
  filter_upwards [] with x
  simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Pi.add_apply] using
    (norm_snd_le x).trans (show ‖x‖ ≤ 1 + ‖x‖^2 by nlinarith [sq_nonneg (‖x‖ - 1)])

/-- Total variation controls the constant part of a kinetic moment
test. The quadratic moment controls its unbounded part. -/
theorem norm_twoPointFourierFirstMomentTwo_sub_le
    (μ ν : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (hμ : Integrable (fun x : ℝ × ℝ => ‖x‖^2) μ.variation)
    (hν : Integrable (fun x : ℝ × ℝ => ‖x‖^2) ν.variation)
    (δ : ℝ) (hδ : 0 < δ) :
    ‖twoPointFourierFirstMomentTwo μ - twoPointFourierFirstMomentTwo ν‖ ≤
      δ * ((∫ x, ‖x‖^2 ∂μ.variation) + (∫ x, ‖x‖^2 ∂ν.variation)) +
        (4 * δ)⁻¹ * (VectorMeasure.etvDist μ ν).toReal := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let f (x : ℝ × ℝ) := Complex.I * (x.2 : ℂ)
  let w (x : ℝ × ℝ) : ℝ := ‖x‖^2
  let σ := (μ - ν).variation
  have hσ : σ ≤ μ.variation + ν.variation := VectorMeasure.variation_sub_le
  have hfσ : IsFiniteMeasure σ := isFiniteMeasure_of_le _ hσ
  have hwσ : Integrable w σ := (hμ.add_measure hν).mono_measure hσ
  have hw_bound : (∫ x, w x ∂σ) ≤ (∫ x, w x ∂μ.variation) + (∫ x, w x ∂ν.variation) := by
    rw [← integral_add_measure hμ hν]
    exact integral_mono_measure hσ (ae_of_all _ fun x => sq_nonneg _) (hμ.add_measure hν)
  have hf_le (x : ℝ × ℝ) : ‖f x‖ ≤ δ * w x + (4 * δ)⁻¹ := by
    have h := sq_nonneg (2 * δ * ‖x‖ - 1)
    have hd : (4 * δ)⁻¹ * (4 * δ) = 1 := inv_mul_cancel₀ (by positivity)
    simp only [f, w, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    refine (norm_snd_le x).trans ((le_of_mul_le_mul_right ?_ (by positivity : 0 < 4*δ)))
    nlinarith only [h, hd]
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp [B]
  unfold twoPointFourierFirstMomentTwo
  rw [← VectorMeasure.integral_sub_vectorMeasure (firstMoment_integrable_of_secondMoment μ hμ)
    (firstMoment_integrable_of_secondMoment ν hν)]
  calc
    _ ≤ ‖B‖ * ∫ x, ‖f x‖ ∂σ := VectorMeasure.norm_integral_le_integral_norm
    _ ≤ ∫ x, ‖f x‖ ∂σ := mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) hB
    _ ≤ ∫ x, δ * w x + (4 * δ)⁻¹ ∂σ :=
      integral_mono ((firstMoment_integrable_of_secondMoment (μ-ν) hwσ).norm)
        ((hwσ.const_mul δ).add (integrable_const _)) hf_le
    _ = δ * (∫ x, w x ∂σ) + (4 * δ)⁻¹ * (VectorMeasure.etvDist μ ν).toReal := by
      rw [integral_add (hwσ.const_mul δ) (integrable_const _), integral_const_mul,
        integral_const, smul_eq_mul, mul_comm ((4*δ)⁻¹)]
      rfl
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hw_bound hδ.le) _

/-- The centred kinetic readout is stable under signed total-variation
convergence when the displacement has a uniform second absolute moment. -/
theorem twoPointFourierFirstMomentTwo_tendsto_of_etvDist {α : Type*} {l : Filter α}
    (μ : α → VectorMeasure (ℝ × ℝ) ℂ) (ν : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure ν.variation]
    (hν : Integrable (fun x : ℝ × ℝ => ‖x‖^2) ν.variation)
    {K : ℝ} (hK : 0 ≤ K)
    (hμ : ∀ᶠ a in l, IsFiniteMeasure (μ a).variation ∧
      Integrable (fun x : ℝ × ℝ => ‖x‖^2) (μ a).variation ∧
      (∫ x, ‖x‖^2 ∂(μ a).variation) + (∫ x, ‖x‖^2 ∂ν.variation) ≤ K)
    (hlim : Tendsto (fun a => VectorMeasure.etvDist (μ a) ν) l (𝓝 0)) :
    Tendsto (fun a => twoPointFourierFirstMomentTwo (μ a)) l (𝓝 (twoPointFourierFirstMomentTwo ν)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let δ := ε / (2 * (K+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδK : δ * K ≤ ε / 2 := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (K+1))]
    nlinarith
  have ht : Tendsto (fun a => (4*δ)⁻¹ * (VectorMeasure.etvDist (μ a) ν).toReal) l (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, mul_zero, Function.comp_def] using
      ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim).const_mul ((4*δ)⁻¹)
  filter_upwards [hμ, ht.eventually (gt_mem_nhds (half_pos hε))] with a ha he
  have := ha.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine (norm_twoPointFourierFirstMomentTwo_sub_le (μ a) ν ha.2.1 hν δ hδ).trans_lt ?_
  exact (add_lt_add_of_le_of_lt ((mul_le_mul_of_nonneg_left ha.2.2 hδ.le).trans hδK) he).trans_eq
    (add_halves ε)

/-- The difference between the four-mode kinetic readout and its first
moment is bounded by the second absolute displacement moment. -/
theorem norm_twoPointFourierMeshTwo_sub_firstMoment_le
    (μ : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (h : Integrable (fun x : ℝ × ℝ => ‖x‖^2) μ.variation) {L : ℝ} (hL : 0 < L) :
    ‖twoPointFourierMeshTwo L μ - twoPointFourierFirstMomentTwo μ‖ ≤
      (6 * Real.pi / L) * ∫ x, ‖x‖^2 ∂μ.variation := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let phase (n : ℤ × ℤ) := twoPointFourierPhase (adaptedMode L n)
  let D (x : ℝ × ℝ) := Complex.I * (x.2 : ℂ)
  let mesh : (ℝ × ℝ) → ℂ := (L / (4 * Real.pi)) •
    (phase (0, 0) - phase (0, -1) + phase (-1, 0) - phase (-1, -1))
  have hc (n : ℤ × ℤ) : Continuous (phase n) := by unfold phase twoPointFourierPhase dot; fun_prop
  have hp (n : ℤ × ℤ) : μ.Integrable (phase n) :=
    Integrable.of_bound (hc n).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      simp [phase, twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  have hm : (∫ᵛ x, mesh x ∂[B; μ]) = twoPointFourierMeshTwo L μ := by
    unfold mesh
    rw [VectorMeasure.integral_smul, VectorMeasure.integral_sub
      (((hp (0, 0)).sub (hp (0, -1))).add (hp (-1, 0))) (hp (-1, -1)),
      VectorMeasure.integral_add ((hp (0, 0)).sub (hp (0, -1))) (hp (-1, 0)),
      VectorMeasure.integral_sub (hp (0, 0)) (hp (0, -1))]
    rfl
  have hI : μ.Integrable mesh :=
    ((((hp (0, 0)).sub (hp (0, -1))).add (hp (-1, 0))).sub (hp (-1, -1))).smul _
  rw [← hm, twoPointFourierFirstMomentTwo,
    ← VectorMeasure.integral_sub hI (firstMoment_integrable_of_secondMoment μ h)]
  have hcont : Continuous (mesh - D) := by
    have hMesh : Continuous mesh :=
      ((((hc (0, 0)).sub (hc (0, -1))).add (hc (-1, 0))).sub (hc (-1, -1))).const_smul _
    have hD : Continuous D := by unfold D; fun_prop
    exact hMesh.sub hD
  exact norm_fourierIntegral_le_of_secondMoment μ h _ hcont _
    (norm_fourModeTwo_sub_linear_le hL)

end TiltedIsing.Impl.Reference.GMT20Parameters
