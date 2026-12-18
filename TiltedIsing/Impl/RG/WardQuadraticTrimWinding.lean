-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUniformTrimVariation
import all TiltedIsing.Impl.Reference.PositionQuadraticTrimVariation
import all TiltedIsing.Impl.Reference.PositionUniformTrimVariation
import Mathlib.Tactic

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- A quadratic Taylor branch transports the signed input defect and
pays separately for a change of the wrapped displacement or sign. -/
theorem wardQuadraticTrim_winding_le
    (t r κ κ' : ℝ) [Fact (0 < t)] [Fact (0 < r*t)] [Fact (0 < (r/2)*t)]
    (hr : 0 < r) (hκ : 0 < κ) (hκ' : κ < κ') (k p : ℕ) (moment : ℝ × ℝ → ℝ)
    (hm : Measurable moment) (hMom : ∀ y, ‖moment y‖ ≤ ‖y‖^p)
    (U V : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hStrong : (∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) < ⊤) :
    let s := r/2
    let E := ENNReal.ofReal ((Real.sqrt s)^2 * s^p / s^2)
    let F := ENNReal.ofReal ((Real.sqrt s)^2 / s^2)
    let K := ENNReal.ofReal ((1/2 : ℝ)^p * (((2*p).factorial : ℝ) / (κ/2)^(2*p)))
    let C := E⁻¹ * K * F
    let D := ENNReal.ofReal (r⁻¹^p * (4 * ((2*p+4).factorial : ℝ) /
      (κ/2)^(2*p+4) * Real.exp (2*κ)))
    let A := nativePositionQuadraticTaylorRow (referenceUV_wrappedCoefficientReanchor t (.inl 0))
      (nativeSquareQuadraticDisplacement t) k moment
    let B := nativePositionQuadraticTaylorRowP k moment
    (∫⁻ x, referenceUV_torusSteinerWeight (s*t) κ (s • x) ∂(A U - B V).variation) ≤
      C * (∫⁻ x, referenceUV_torusSteinerWeight (r*t) κ (r • x) ∂(U-V).variation) +
      (C+D) * (ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (r*(t/4)))) *
        ∫⁻ x, referencePlanar_steinerWeight κ' (r • x) ∂V.variation) := by
  classical
  let Quad := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let pin : Fin 2 ⊕ Fin 0 := .inl 0
  let s := r/2
  let E := ENNReal.ofReal ((Real.sqrt s)^2 * s^p / s^2)
  let F := ENNReal.ofReal ((Real.sqrt s)^2 / s^2)
  let K := ENNReal.ofReal ((1/2 : ℝ)^p * (((2*p).factorial : ℝ) / (κ/2)^(2*p)))
  let C := E⁻¹ * K * F
  let D := ENNReal.ofReal (r⁻¹^p * (4 * ((2*p+4).factorial : ℝ) /
    (κ/2)^(2*p+4) * Real.exp (2*κ)))
  let S := {x : Quad | ∀ j, ‖x j - x pin‖ ≤ t / 4}
  let W (x : Quad) := referencePlanar_steinerWeight κ (r • x)
  let W' (x : Quad) := referencePlanar_steinerWeight κ' (r • x)
  let tail := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (r*(t/4))))
  have hS : MeasurableSet S := by
    rw [show S = ⋂ j : Fin 2 ⊕ Fin 0, {x : Quad | ‖x j - x pin‖ ≤ t/4} by
      ext x
      simp [S]]
    exact MeasurableSet.iInter fun j => measurableSet_le
      (((measurable_pi_apply j : Measurable (fun x : Quad => x j)).sub
        (measurable_pi_apply pin)).norm) measurable_const
  have hTail : (∫⁻ x in Sᶜ, W x ∂V.variation) ≤ tail*(∫⁻ x, W' x ∂V.variation) := by
    have hPoint (x : Quad) (hx : x ∈ Sᶜ) : W x ≤ tail * W' x := by
      have hFar : ∃ j, t/4 < ‖x j - x pin‖ := by
        simpa only [S, mem_compl_iff, mem_setOf_eq, not_forall, not_le] using hx
      obtain ⟨j, hj⟩ := hFar
      have hDist := referenceUV_sqrt_dist_le_steinerLength
        (Finset.mem_image_of_mem (r • x) (Finset.mem_univ j))
        (Finset.mem_image_of_mem (r • x) (Finset.mem_univ pin))
      have hLen : Real.sqrt (r*(t/4)) ≤ referenceUV_steinerLength (Finset.univ.image (r • x)) := by
        change Real.sqrt (dist (r • x j) (r • x pin)) ≤ _ at hDist
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le] at hDist
        exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hj.le hr.le)).trans hDist
      unfold W W' tail referencePlanar_steinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm (Real.exp _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hLen (show 0 ≤ 2*(κ'-κ) by linarith)]
    refine (setLIntegral_mono' hS.compl hPoint).trans
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
    have hMeas : Measurable W' :=
      (referencePlanar_steinerWeight_measurable κ').comp (measurable_const_smul r)
    rw [lintegral_const_mul _ hMeas]
  have hV : (∫⁻ x, W x ∂V.variation) < ⊤ :=
    (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' κ hκ'.le
      (r • x)).trans_lt hStrong
  let A := nativePositionQuadraticTaylorRow (referenceUV_wrappedCoefficientReanchor t pin)
    (nativeSquareQuadraticDisplacement t) k moment
  let B := nativePositionQuadraticTaylorRowP k moment
  let Win (x : Quad) := referenceUV_torusSteinerWeight (r*t) κ (r • x)
  let Wout (x : Quad) := referenceUV_torusSteinerWeight (s*t) κ (s • x)
  let Y := V.restrict S
  let Z := V.restrict Sᶜ
  haveI : IsFiniteMeasure Y.variation := by
    dsimp only [Y]
    rw [VectorMeasure.variation_restrict hS]
    infer_instance
  haveI : IsFiniteMeasure Z.variation := by
    dsimp only [Z]
    rw [VectorMeasure.variation_restrict hS.compl]
    infer_instance
  haveI : IsFiniteMeasure (U-V).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hY : (∫⁻ x, W x ∂Y.variation) < ⊤ := by
    rw [show Y = V.restrict S from rfl, VectorMeasure.variation_restrict hS]
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt hV
  have hEq : A Y = B Y :=
    nativePositionQuadraticTrim_restrict_eq_plane t k moment hm V S hS
      (fun _ hx => hx) (quadraticMoment_wrap_integrable t p moment hm hMom Y)
  have hZ : V-Y = Z := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (VectorMeasure.restrict_add_restrict_compl (v := V) hS).symm
  have hSub (M N : VectorMeasure Quad ℂ) [IsFiniteMeasure M.variation]
      [IsFiniteMeasure N.variation] : A (M-N) = A M - A N :=
    positionQuadraticTorusTaylor_sub t k moment hm ((t/2)^p)
      (fun y hy => (hMom y).trans (pow_le_pow_left₀ (norm_nonneg _) hy p)) M N
  have hAZ : A V - A Y = A Z := by rw [← hSub, hZ]
  have hBZ : B V - B Y = B Z := by
    rw [← quadraticRow_plane_sub r κ hr hκ k p moment hm hMom V Y hV hY, hZ]
  have hSplit : A U - B V = A (U - V) + (A Z - B Z) := by
    rw [hSub, ← hAZ, ← hBZ, hEq]
    abel
  have hA (M : VectorMeasure Quad ℂ) [IsFiniteMeasure M.variation] :
      (∫⁻ x, Wout x ∂(A M).variation) ≤ C * ∫⁻ x, Win x ∂M.variation :=
    quadraticRow_weight_le t r κ hr hκ k p moment hm hMom M
  have hAZBound : (∫⁻ x, Wout x ∂(A Z).variation) ≤ C * ∫⁻ x in Sᶜ, W x ∂V.variation := by
    refine (hA Z).trans (mul_le_mul' le_rfl ?_)
    rw [show Z = V.restrict Sᶜ from rfl, VectorMeasure.variation_restrict hS.compl]
    exact lintegral_mono fun x => referencePlanar_torusSteinerWeight_le_planar
      (r*t) κ hκ.le (r • x)
  have hBZBound : (∫⁻ x, Wout x ∂(B Z).variation) ≤ D * ∫⁻ x in Sᶜ, W x ∂V.variation := by
    refine (lintegral_mono (fun x =>
      referencePlanar_torusSteinerWeight_le_planar (s*t) κ hκ.le (s • x))).trans ?_
    have h := nativePositionQuadraticTaylorRowP_weight_le r κ hr hκ k p moment hm hMom Z
    rw [show Z = V.restrict Sᶜ from rfl, VectorMeasure.variation_restrict hS.compl] at h
    exact h
  have hDefect : (∫⁻ x, Wout x ∂(A U - B V).variation) ≤
      C * (∫⁻ x, Win x ∂(U - V).variation) + (C+D) * ∫⁻ x in Sᶜ, W x ∂V.variation := by
    rw [hSplit, add_mul]
    refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans ?_
    rw [lintegral_add_measure]
    refine add_le_add (hA (U - V)) ((lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_)
    rw [lintegral_add_measure]
    exact add_le_add hAZBound hBZBound
  exact hDefect.trans (add_le_add le_rfl (mul_le_mul' le_rfl hTail))

end TiltedIsing.Impl.RG.Weak51.WardMerger
