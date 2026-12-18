-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeTransport
public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingFourier
public import TiltedIsing.Impl.RG.ReferencePlanarPhysicalPositions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-! # The physical plane pairing of a C.3 endpoint

The proof of Lemma 5.49 [`lem:gaussian-uv-input`]. Transport the pinned canonical measure
to physical positions before applying the lattice sampler. The equality
on the sampling plateau gives the germ at zero of the conserved pairing.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

/-- The change from physical positions to the compact-width C.3 units. -/
@[expose] noncomputable def nativeUVC3PositionEquiv (P : GMT20Parameters)
    (s : ℝ) (hs : 0 < s) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (show (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) from
    { toFun := fun x => s • P.chartTranspose x
      invFun := fun y => P.chartInvTranspose (s⁻¹ • y)
      left_inv := fun x => by
        change P.chartInvTranspose (s⁻¹ • (s • P.chartTranspose x)) = x
        rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, P.chartInvTranspose_chartTranspose]
      right_inv := fun y => by
        change s • P.chartTranspose (P.chartInvTranspose (s⁻¹ • y)) = y
        rw [P.chartTranspose_chartInvTranspose, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      map_add' := fun x y => by rw [P.chartTranspose_add, smul_add]
      map_smul' := fun t x => by
        ext <;> simp [chartTranspose, smul_eq_mul] <;> ring }).toContinuousLinearEquiv

/-- The original physical momentum (q) is paired with the canonical
momentum (s⁻¹\mathcal M^{-1}q) in the compact-width units. -/
theorem nativeUVC3PositionEquiv_symm_phase (P : GMT20Parameters) (s : ℝ) (hs : 0 < s)
    (q x : ℝ × ℝ) :
    o4WardSamplingPhase q ((nativeUVC3PositionEquiv P s hs).symm x) =
      o4WardSamplingPhase (s⁻¹ • P.chartInv q) x := by
  change o4WardSamplingPhase q (P.chartInvTranspose (s⁻¹ • x)) = _
  unfold o4WardSamplingPhase
  congr 2
  apply congrArg Complex.ofReal
  change dot q (P.chartInvTranspose (s⁻¹ • x)) = dot (s⁻¹ • P.chartInv q) x
  conv_lhs => rw [← P.chart_chartInv q, P.dot_chart_chartInvTranspose]
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The physical sampled row reproduces a pinned compact-width
coefficient on conserved plane waves. The signed measure is pushed
forward in every slot, including at coincidences. -/
theorem packet7C3PlaneSample_fourier
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j n : ℕ)
    (q : Fin (n+1) → ℝ × ℝ) (hq : ∀ i, ‖q i‖ ≤ jetEnlargedSamplingRadius G j)
    (hzero : ∑ i, q i = 0)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let P := packet7C3Parameters G
    let e := (nativeUVC3PositionEquiv P s hs).symm
    let ν := μ.map (fun x => e ∘ x)
    let k := (jetF54SamplingKernel G).kernel G.shell j
    let F (y : RGAnchoredPositionTuple n) := referencePlanar_sampledValue k ν y.val *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))
    Summable F ∧ (∑' y, F y) =
      ∫ᵛ x, (∏ i, o4WardSamplingPhase (s⁻¹ • P.chartInv (q i)) (x i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro P e ν k F
  let E (x : Fin (n+1) → ℝ × ℝ) := e ∘ x
  let f (x : Fin (n+1) → ℝ × ℝ) := ∏ i, o4WardSamplingPhase (q i) (x i)
  have hE : Measurable E :=
    Measurable.of_eval fun i => e.continuous.measurable.comp (measurable_pi_apply i)
  have hf : Continuous f :=
    continuous_finsetProd _ fun i _ => (o4WardSamplingPhase_continuous _).comp
      (continuous_apply i)
  have hi : μ.Integrable (f ∘ E) := by
    refine Integrable.of_bound (hf.measurable.comp hE).aestronglyMeasurable 1 ?_
    filter_upwards [] with x
    simp [f, norm_prod, o4WardSamplingPhase_norm]
  letI : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  obtain ⟨hF, h⟩ := o4Ward_f54Sampling_pinned_fourier G j n q hq hzero ν
    (referencePlanar_positionMap_pin e 0 μ hpin)
  refine ⟨hF, h.trans ?_⟩
  change (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map E]) = _
  rw [VectorMeasure.integral_map hE hf.measurable.aestronglyMeasurable hi]
  congr 1
  funext x
  exact Finset.prod_congr rfl fun i _ => nativeUVC3PositionEquiv_symm_phase P s hs (q i) (x i)

private theorem eventually_scaled_mem_plateau
    (G : AdaptedInfraredCutoffData) (j n : ℕ) (q : Fin (n+1) → ℝ × ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, ‖t • q i‖ ≤ jetEnlargedSamplingRadius G j := by
  have hr : 0 < jetEnlargedSamplingRadius G j := by
    unfold jetEnlargedSamplingRadius
    exact mul_pos (zero_lt_one.trans_le (le_max_left _ _))
      (mul_pos (by norm_num) (div_pos G.shell.dStar.property (by positivity)))
  apply Filter.eventually_all.mpr
  intro i
  have hc : Continuous (fun t : ℝ => ‖t • q i‖) := by fun_prop
  exact (hc.continuousAt.eventually_lt continuousAt_const (by simpa using hr)).mono
    fun _ ht => ht.le

/-- The conserved Fourier pairings have the same germ along every
direction through zero, after transporting the momenta to the
compact-width units. -/
theorem packet7C3PlaneSample_fourier_germ
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j n : ℕ)
    (q : Fin (n+1) → ℝ × ℝ) (hzero : ∑ i, q i = 0)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let P := packet7C3Parameters G
    let e := (nativeUVC3PositionEquiv P s hs).symm
    let ν := μ.map (fun x => e ∘ x)
    let k := (jetF54SamplingKernel G).kernel G.shell j
    (fun t : ℝ => ∑' y : RGAnchoredPositionTuple n, referencePlanar_sampledValue k ν y.val *
      ∏ i, o4WardSamplingPhase (t • q i) (rgIntegerDisplacement (y.val i))) =ᶠ[𝓝 0]
    fun t : ℝ => ∫ᵛ x, (∏ i, o4WardSamplingPhase (s⁻¹ • P.chartInv (t • q i)) (x i))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro P e ν k
  filter_upwards [eventually_scaled_mem_plateau G j n q] with t ht
  exact (packet7C3PlaneSample_fourier G s hs j n (fun i => t • q i) ht
    (by rw [← Finset.smul_sum, hzero, smul_zero]) μ hpin).2

/-- Directional localization at zero reads the same jets on the
physical lattice and on the pinned canonical coefficient. -/
theorem packet7C3PlaneSample_fourier_iteratedDeriv_zero
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j n d : ℕ)
    (q : Fin (n+1) → ℝ × ℝ) (hzero : ∑ i, q i = 0)
    (μ : VectorMeasure (Fin (n+1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) :
    let P := packet7C3Parameters G
    let e := (nativeUVC3PositionEquiv P s hs).symm
    let ν := μ.map (fun x => e ∘ x)
    let k := (jetF54SamplingKernel G).kernel G.shell j
    iteratedDeriv d (fun t : ℝ => ∑' y : RGAnchoredPositionTuple n,
      referencePlanar_sampledValue k ν y.val *
        ∏ i, o4WardSamplingPhase (t • q i) (rgIntegerDisplacement (y.val i))) 0 =
    iteratedDeriv d (fun t : ℝ =>
      ∫ᵛ x, (∏ i, o4WardSamplingPhase (s⁻¹ • P.chartInv (t • q i)) (x i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) 0 := by
  intro P e ν k
  exact (packet7C3PlaneSample_fourier_germ G s hs j n q hzero μ hpin).iteratedDeriv_eq d

end TiltedIsing.Impl.Reference
