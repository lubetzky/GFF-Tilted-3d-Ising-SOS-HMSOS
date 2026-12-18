-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceLineContinuity
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceProductCauchy
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # Joint analyticity from complex line restrictions of a reference history -/

public section

namespace TiltedIsing.Impl.RG

open Complex Metric MeasureTheory Set
open scoped Real

private noncomputable def referenceCircleIntegral (n : ℕ) :
    C(Fin n → ReferenceCircleAngle, ℂ) →L[ℂ] ℂ := by
  let μ := referenceCircleMeasure n
  let L : C(Fin n → ReferenceCircleAngle, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun a f => integral_smul a (fun x => f x) }
  apply L.mkContinuous (μ.real univ)
  intro f
  change ‖∫ x, f x ∂μ‖ ≤ μ.real univ * ‖f‖
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (μ := μ)
    (Filter.Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm f x)

private theorem referenceCircleIntegral_apply (n : ℕ) (f : C(Fin n → ReferenceCircleAngle, ℂ)) :
    referenceCircleIntegral n f = ∫ x, f x ∂referenceCircleMeasure n := rfl

/-- A bounded reference readout analytic on all complex affine lines is jointly analytic at the
centre of a finite-dimensional coordinate ball. The product Cauchy kernel is inverted in the
Banach algebra of continuous functions on the product of circles. -/
theorem coefficientRg_analyticAt_zero_of_analytic_lines
    {n : ℕ} (f : (Fin n → ℂ) → ℂ) {R M : ℝ} (hR : 0 < R)
    (hM : 0 ≤ M) (hb : ∀ y ∈ ball 0 R, ‖f y‖ ≤ M)
    (ha : ∀ x v : Fin n → ℂ, ∀ t : ℂ, x + t • v ∈ ball 0 R →
      AnalyticAt ℂ (fun u : ℂ => f (x + u • v)) t) :
    AnalyticAt ℂ f 0 := by
  classical
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hsub : closedBall (0 : Fin n → ℂ) r ⊆ ball 0 R := fun y hy =>
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt (by dsimp [r]; linarith))
  have hf := (coefficientRg_continuousOn_ball_of_analytic_lines f 0 hM hb ha).mono hsub
  let A := C(Fin n → ReferenceCircleAngle, ℂ)
  let P (i : Fin n) : A := ⟨fun t => circleMap 0 r (t i),
    (continuous_circleMap 0 r).comp (continuous_subtype_val.comp (continuous_apply i))⟩
  have hP (i : Fin n) (t : Fin n → ReferenceCircleAngle) : ‖P i t‖ = r := by
    change ‖circleMap 0 r (t i)‖ = r
    rw [norm_circleMap_zero, abs_of_pos hr]
  let V (i : Fin n) : (Fin n → ℂ) →L[ℂ] A :=
    (ContinuousLinearMap.const (R := ℂ) (Fin n → ReferenceCircleAngle)).comp (ContinuousLinearMap.proj i)
  let Q (y : Fin n → ℂ) : A := ∏ i, (P i - V i y)
  have hQ (y : Fin n → ℂ) (t : Fin n → ReferenceCircleAngle) :
      Q y t = ∏ i, (P i t - y i) := by
    change ContinuousMap.evalAlgHom (S := ℂ) (R := ℂ) t (Q y) = _
    rw [show Q y = ∏ i, (P i - V i y) from rfl, map_prod]
    rfl
  have hne (y : Fin n → ℂ) (hy : ‖y‖ < r) (t : Fin n → ReferenceCircleAngle) :
      Q y t ≠ 0 := by
    rw [hQ]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ he
    have hyi := (norm_le_pi_norm y i).trans_lt hy
    have hh := hP i t
    rw [sub_eq_zero.mp he] at hh
    exact hyi.ne hh
  let J (y : Fin n → ℂ) (hy : ‖y‖ < r) : A :=
    ⟨fun t => (Q y t)⁻¹, (Q y).continuous.inv₀ (hne y hy)⟩
  have hunit (y : Fin n → ℂ) (hy : ‖y‖ < r) : IsUnit (Q y) := by
    refine ⟨⟨Q y, J y hy, ?_, ?_⟩, rfl⟩
    · ext t
      exact mul_inv_cancel₀ (hne y hy t)
    · ext t
      exact inv_mul_cancel₀ (hne y hy t)
  have hQa : AnalyticAt ℂ Q 0 := Finset.analyticAt_fun_prod Finset.univ fun i _ =>
    analyticAt_const.sub ((V i).analyticAt _)
  have hIa : AnalyticAt ℂ (fun y => Ring.inverse (Q y)) 0 := by
    obtain ⟨u, hu⟩ := hunit 0 (by simpa using hr)
    have hi : AnalyticAt ℂ (Ring.inverse : A → A) (Q 0) := by
      rw [← hu]
      exact analyticAt_inverse (𝕜 := ℂ) u
    exact hi.comp hQa
  let B : A := ⟨fun t => ((2 * (Real.pi : ℂ))⁻¹ ^ n * ∏ i, P i t) *
      f (fun i => P i t), by
    have hcont : Continuous (fun t => f (fun i => P i t)) :=
      hf.comp_continuous (continuous_pi fun i => (P i).continuous) (fun t =>
        mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg hr.le).mpr (fun i => (hP i t).le)))
    exact (continuous_const.mul (continuous_finsetProd _ fun i _ => (P i).continuous)).mul hcont⟩
  let g (y : Fin n → ℂ) := referenceCircleIntegral n (B * Ring.inverse (Q y))
  have hg : AnalyticAt ℂ g 0 := ((referenceCircleIntegral n).analyticAt _).comp
    (analyticAt_const.mul hIa)
  refine hg.congr (Filter.eventuallyEq_of_mem (ball_mem_nhds (0 : Fin n → ℂ) hr) ?_)
  intro y hy
  have hy' := mem_ball_zero_iff.mp hy
  have hI (t : Fin n → ReferenceCircleAngle) : Ring.inverse (Q y) t = (Q y t)⁻¹ := by
    have h := congrArg (fun b : A => b t) (Ring.mul_inverse_cancel (Q y) (hunit y hy'))
    change Q y t * Ring.inverse (Q y) t = 1 at h
    exact eq_inv_of_mul_eq_one_right h
  have hcoord : ∀ x i z, Function.update x i z ∈ closedBall (0 : Fin n → ℂ) r →
      DifferentiableAt ℂ (fun u => f (Function.update x i u)) z := by
    intro x i z hz
    let a := Function.update x i 0
    let e : Fin n → ℂ := Pi.single i 1
    have he (u : ℂ) : a + u • e = Function.update x i u := by
      ext j
      by_cases hj : j = i
      · subst j; simp [a, e]
      · simp [a, e, hj]
    simpa only [he] using (ha a e z (he z ▸ hsub hz)).differentiableAt
  rw [show g y = referenceCircleIntegral n (B * Ring.inverse (Q y)) from rfl,
    referenceCircleIntegral_apply]
  convert referenceCircle_productCauchy f hr hf hcoord y hy' using 2
  funext t
  change B t * Ring.inverse (Q y) t = _
  rw [hI, hQ]
  unfold referenceCircleWeight
  change ((2 * (Real.pi : ℂ))⁻¹ ^ n * ∏ i, P i t) * f (fun i => P i t) *
    (∏ i, (P i t - y i))⁻¹ =
      (∏ i, ((2 * (Real.pi : ℂ))⁻¹ * (P i t * (P i t - y i)⁻¹))) * f (fun i => P i t)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib]
  ring

end TiltedIsing.Impl.RG
