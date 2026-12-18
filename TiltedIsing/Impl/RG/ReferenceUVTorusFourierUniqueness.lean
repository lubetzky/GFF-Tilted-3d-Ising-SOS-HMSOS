-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TiltedIsing.Impl.RG.ReferenceUVKernelUniqueness
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic

/-! # Fourier test determination on a torus product

After absorbing the antiperiodic character into a fixed phase, one
has coefficient measures on an ordinary product of circles. Testing
all Fourier modes there determines the entire measure, including
collision mass.
-/

public section

open MeasureTheory Set UnitAddTorus
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem continuousMap_integrable {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : VectorMeasure K ℂ) [IsFiniteMeasure μ.variation] (f : C(K, ℝ)) :
    μ.Integrable f :=
  Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall f.norm_coe_le_norm)

private noncomputable def continuousTestPairing {K : Type*}
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : VectorMeasure K ℂ) [IsFiniteMeasure μ.variation] : C(K, ℝ) →L[ℝ] ℂ :=
  let F : C(K, ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun f => ∫ᵛ x, f x ∂•μ
      map_add' := fun f g => VectorMeasure.integral_fun_add
        (continuousMap_integrable μ f) (continuousMap_integrable μ g)
      map_smul' := fun c f => VectorMeasure.integral_fun_smul μ _ c f }
  F.mkContinuous (μ.variation.real univ) fun f => by
    change ‖∫ᵛ x, f x ∂•μ‖ ≤ μ.variation.real univ * ‖f‖
    calc
      _ ≤ ‖f‖ * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℂ →L[ℝ] ℂ)‖ *
          μ.variation.real univ := VectorMeasure.norm_integral_le_of_norm_le_const
        (Filter.Eventually.of_forall f.norm_coe_le_norm)
      _ ≤ ‖f‖ * 1 * μ.variation.real univ := by
        gcongr
        exact ContinuousLinearMap.opNorm_lsmul_le
      _ = _ := by ring

/-- Matching all periodic Fourier pairings determines finite complex
coefficient measures on the product torus. The real and imaginary
pairings use real tests against the same signed coefficient measures. -/
theorem referenceUV_torusKernel_ext_of_fourierTests
    {I : Type*} [Fintype I] {μ ν : VectorMeasure (UnitAddTorus I) ℂ}
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (h : ∀ p : I → ℤ,
      (∫ᵛ x, (mFourier p x).re ∂•μ) = (∫ᵛ x, (mFourier p x).re ∂•ν) ∧
      (∫ᵛ x, (mFourier p x).im ∂•μ) = (∫ᵛ x, (mFourier p x).im ∂•ν)) :
    μ = ν := by
  let X := UnitAddTorus I
  let P := continuousTestPairing μ - continuousTestPairing ν
  let R : C(ℂ, ℝ) := ⟨Complex.re, Complex.continuous_re⟩
  let J : C(ℂ, ℝ) := ⟨Complex.im, Complex.continuous_im⟩
  let K : Submodule ℂ C(X, ℂ) :=
    { carrier := {f | P (R.comp f) = 0 ∧ P (J.comp f) = 0}
      zero_mem' := by simp [R, J]
      add_mem' := by
        intro f g hf hg
        change P (R.comp f) = 0 ∧ P (J.comp f) = 0 at hf
        change P (R.comp g) = 0 ∧ P (J.comp g) = 0 at hg
        change P (R.comp (f+g)) = 0 ∧ P (J.comp (f+g)) = 0
        rw [show R.comp (f+g) = R.comp f + R.comp g from
          ContinuousMap.ext fun x => Complex.add_re _ _,
          show J.comp (f+g) = J.comp f + J.comp g from
          ContinuousMap.ext fun x => Complex.add_im _ _]
        simp only [map_add, hf.1, hf.2, hg.1, hg.2, add_zero, and_self]
      smul_mem' := by
        intro c f hf
        change P (R.comp f) = 0 ∧ P (J.comp f) = 0 at hf
        change P (R.comp (c • f)) = 0 ∧ P (J.comp (c • f)) = 0
        rw [show R.comp (c • f) = c.re • R.comp f - c.im • J.comp f from
          ContinuousMap.ext fun x => Complex.mul_re _ _,
          show J.comp (c • f) = c.re • J.comp f + c.im • R.comp f from
          ContinuousMap.ext fun x => Complex.mul_im _ _]
        simp [hf.1, hf.2] }
  have hk : IsClosed (K : Set C(X, ℂ)) :=
    (isClosed_eq (P.continuous.comp R.continuous_postcomp) continuous_const).inter
      (isClosed_eq (P.continuous.comp J.continuous_postcomp) continuous_const)
  have hs : Submodule.span ℂ (Set.range (mFourier (d := I))) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    change (∫ᵛ x, (mFourier p x).re ∂•μ) - (∫ᵛ x, (mFourier p x).re ∂•ν) = 0 ∧
      (∫ᵛ x, (mFourier p x).im ∂•μ) - (∫ᵛ x, (mFourier p x).im ∂•ν) = 0
    exact ⟨sub_eq_zero.mpr (h p).1, sub_eq_zero.mpr (h p).2⟩
  have hall : ∀ f : C(X, ℂ), f ∈ K := by
    intro f
    apply closure_minimal hs hk
    change f ∈ (Submodule.span ℂ (Set.range (mFourier (d := I)))).topologicalClosure
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  apply referenceUV_kernel_ext_of_productTests
  intro φ hφ _
  let f : C(X, ℂ) := ⟨fun x => (∏ i, φ i (x i) : ℝ),
    Complex.continuous_ofReal.comp
      (continuous_finsetProd _ fun i _ => (hφ i).comp (continuous_apply i))⟩
  have hf := (hall f).1
  change (∫ᵛ x, ((f x).re) ∂•μ) - (∫ᵛ x, ((f x).re) ∂•ν) = 0 at hf
  exact sub_eq_zero.mp hf

end TiltedIsing.Impl.RG
