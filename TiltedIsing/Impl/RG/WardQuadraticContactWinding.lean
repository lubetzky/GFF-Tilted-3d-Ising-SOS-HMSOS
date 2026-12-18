-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUniformQuadraticContact
import TiltedIsing.Impl.Reference.PositionQuadraticTrimAgreement
import TiltedIsing.Impl.Reference.PositionHistorySlopeLimit
import TiltedIsing.Impl.Reference.PositionWrapEventually
import TiltedIsing.Impl.RG.ReferencePlanarLocalReadoutFromVariation
import TiltedIsing.Impl.Reference.PositionHistoryContactLimit
import Mathlib.Tactic

public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

/-- Testing a quadratic contact at the scaled displacement bounds its
signed defect without a shell-dependent loss on the slope component. -/
theorem wardQuadraticContactTest_winding_le
    (T R κ κ' : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R) (hκ : 0 ≤ κ) (hκ' : κ < κ')
    (U V : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (test : ℝ × ℝ → ℂ) (hTest : Measurable test) (hNorm : ∀ y, ‖test y‖ ≤ 1+‖y‖)
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) < ⊤)
    (hV : (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂V.variation) < ⊤) :
    let S := referenceUV_positiveWrap T (.inl 0 : Fin 2 ⊕ Fin 0)
    let F x := test (R • nativeSquareQuadraticDisplacement T x)
    let G x := test (R • (x (.inl 1) - x (.inl 0)))
    ‖(∫ᵛ x, S.piecewise F (-F) x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) -
      (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ; V])‖ₑ ≤
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U-V).variation) +
      3 * (ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) *
        ∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂V.variation) := by
  classical
  intro S F G
  let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let pin : Fin 2 ⊕ Fin 0 := .inl 0
  let slot : Fin 2 ⊕ Fin 0 := .inl 1
  let g (x : X) := S.piecewise F (-F) x
  let w (x : X) := referenceUV_torusSteinerWeight (R*T) κ (R • x)
  let v (x : X) := referencePlanar_steinerWeight κ (R • x)
  let v' (x : X) := referencePlanar_steinerWeight κ' (R • x)
  let good := {x : X | ∀ i, ‖x i-x pin‖ ≤ T/4}
  let tail := ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4))))
  have hv : Measurable v := (referencePlanar_steinerWeight_measurable κ).comp (measurable_const_smul R)
  have hv' : Measurable v' := (referencePlanar_steinerWeight_measurable κ').comp (measurable_const_smul R)
  have hgood : MeasurableSet good := by
    rw [show good = ⋂ i : Fin 2 ⊕ Fin 0, {x : X | ‖x i-x pin‖ ≤ T/4} by ext x; simp [good]]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (((measurable_pi_apply i : Measurable (fun x : X => x i)).sub (measurable_pi_apply pin)).norm)
      measurable_const
  have htail : (∫⁻ x in goodᶜ, v x ∂V.variation) ≤ tail*(∫⁻ x, v' x ∂V.variation) := by
    have hPoint (x : X) (hx : x ∈ goodᶜ) : v x ≤ tail*v' x := by
      obtain ⟨i, hi⟩ : ∃ i, T/4 < ‖x i-x pin‖ := by
        simpa only [good, mem_compl_iff, mem_setOf_eq, not_forall, not_le] using hx
      have hDist := referenceUV_sqrt_dist_le_steinerLength
        (Finset.mem_image_of_mem (R • x) (Finset.mem_univ i))
        (Finset.mem_image_of_mem (R • x) (Finset.mem_univ pin))
      have hLen : Real.sqrt (R*(T/4)) ≤ referenceUV_steinerLength (Finset.univ.image (R • x)) := by
        change Real.sqrt (dist (R • x i) (R • x pin)) ≤ _ at hDist
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hR.le] at hDist
        exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hi.le hR.le)).trans hDist
      unfold v v' tail referencePlanar_steinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm (Real.exp _), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hLen (show 0 ≤ 2*(κ'-κ) by linarith)]
    refine (setLIntegral_mono' hgood.compl hPoint).trans
      ((lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_)
    rw [lintegral_const_mul _ hv']
  have hEq (x : X) (hx : x ∈ good) : g x = G x := by
    obtain ⟨he, him⟩ := referencePlanar_wrapReanchor_eq_of_close T pin x hx
    have hp : x ∈ S := by
      change referenceUV_liftSign (referenceUV_wrapImages T pin x) = 1
      rw [him, referenceUV_liftSign_zero]
    simp only [g, piecewise_eq_of_mem _ _ _ hp, F, G, nativeSquareQuadraticDisplacement]
    change test (R • referenceUV_wrapReanchor T pin x slot) = _
    rw [he]
    rfl
  have hgw (x : X) : ‖g x‖ₑ ≤ w x := by
    let d := nativeSquareQuadraticDisplacement T x
    have hNormg : ‖g x‖ ≤ 1+‖R • d‖ := by
      by_cases hx : x ∈ S
      · simpa only [g, piecewise_eq_of_mem _ _ _ hx, F, d] using hNorm (R • d)
      · simpa only [g, piecewise_eq_of_notMem _ _ _ hx, Pi.neg_apply, norm_neg, F, d] using hNorm (R • d)
    let q (i : Fin 2 ⊕ Fin 0) := referenceUV_toSquareTorus (R*T) (R • x i)
    have hScale (y : ℝ × ℝ) :
        ‖referenceUV_toSquareTorus (R*T) (R • y)‖ = R*‖referenceUV_toSquareTorus T y‖ := by
      simp only [referenceUV_toSquareTorus, Prod.norm_def, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, AddCircle.norm_coe_mul, abs_of_pos hR, mul_max_of_nonneg _ _ hR.le]
    have he : ‖referenceUV_squareCellLift (R*T) (q slot-q pin)‖ = ‖R • d‖ := by
      rw [referenceUV_squareCellLift_norm _ Fact.out, show q slot-q pin =
        referenceUV_toSquareTorus (R*T) (R • (x slot-x pin)) by
          dsimp only [q]; rw [smul_sub, referencePlanar_toSquareTorus_sub],
        hScale, norm_smul, Real.norm_of_nonneg hR.le]
      change _ = R*‖referenceUV_squareCellLift T (referenceUV_toSquareTorus T (x slot-x pin))‖
      rw [referenceUV_squareCellLift_norm _ Fact.out]
    have hTestw := referencePlanar_scaledTorus_localTest_le_weight T R κ hκ x slot pin
    change ENNReal.ofReal (1+‖referenceUV_squareCellLift (R*T) (q slot-q pin)‖) ≤ w x at hTestw
    rw [he] at hTestw
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hNormg).trans hTestw
  have hGv (x : X) : ‖G x‖ₑ ≤ 2*v x := by
    let W := referencePlanar_steinerWeight 0 (R • x)
    have hW : W ≠ ⊤ := ENNReal.ofReal_ne_top
    have hW1 : 1 ≤ W.toReal := by
      have h := referencePlanar_steinerWeight_one_le 0 le_rfl (R • x)
      exact_mod_cast ENNReal.toReal_mono hW h
    have hN := norm_sub_le_inv_mul_steinerWeight_zero (R := 1) zero_lt_one (R • x) pin slot
    have hN' : ‖R • (x slot-x pin)‖ ≤ W.toReal := by
      rw [smul_sub]
      change ‖(R • x) slot - (R • x) pin‖ ≤ W.toReal
      simpa only [inv_one, one_mul, one_smul, W] using hN
    have hG' : ‖G x‖ ≤ 2*W.toReal := (hNorm _).trans (by linarith)
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hG').trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hW]
    exact mul_le_mul' le_rfl (referencePlanar_steinerWeight_mono_parameter κ 0 hκ (R • x))
  have hwv (x : X) : w x ≤ v x := referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ _
  have hvv (x : X) : v x ≤ v' x := referencePlanar_steinerWeight_mono_parameter κ' κ hκ'.le _
  have hFm : Measurable F := hTest.comp (((measurable_pi_apply slot).comp
    (referenceUV_wrapReanchor_measurable T pin)).const_smul R)
  have hgm : Measurable g := hFm.piecewise (referenceUV_positiveWrap_measurable T pin) hFm.neg
  have hGm : Measurable G := hTest.comp (((measurable_pi_apply slot).sub (measurable_pi_apply pin)).const_smul R)
  have hUi : U.Integrable g :=
    ⟨hgm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ((lintegral_mono hgw).trans_lt hU)⟩
  have hVi : V.Integrable g := ⟨hgm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr
    ((lintegral_mono fun x => (hgw x).trans ((hwv x).trans (hvv x))).trans_lt hV)⟩
  have hGi : V.Integrable G := by
    refine ⟨hGm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    refine (lintegral_mono fun x => (hGv x).trans (mul_le_mul' le_rfl (hvv x))).trans_lt ?_
    rw [lintegral_const_mul _ hv']
    exact ENNReal.mul_lt_top (by norm_num) hV
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hB : ‖B‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le _ _)
  have hSplit : (∫ᵛ x, g x ∂[B;U]) - (∫ᵛ x, G x ∂[B;V]) =
      (∫ᵛ x, g x ∂[B;U-V]) + (∫ᵛ x, g x-G x ∂[B;V]) := by
    rw [VectorMeasure.integral_sub_vectorMeasure hUi hVi, VectorMeasure.integral_fun_sub hVi hGi]
    abel
  change ‖(∫ᵛ x, g x ∂[B;U]) - (∫ᵛ x, G x ∂[B;V])‖ₑ ≤ _
  rw [hSplit]
  refine (enorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact VectorMeasure.enorm_integral_le_lintegral_enorm.trans
      ((mul_le_mul' hB (lintegral_mono hgw)).trans_eq (one_mul _))
  · have hPoint (x : X) : ‖g x-G x‖ₑ ≤ goodᶜ.indicator (fun x => 3*v x) x := by
      by_cases hx : x ∈ good
      · simp [hx, hEq x hx]
      · rw [indicator_of_mem (mem_compl hx)]
        exact (enorm_sub_le ..).trans ((add_le_add ((hgw x).trans (hwv x)) (hGv x)).trans_eq
          (by rw [show (3 : ℝ≥0∞) = 1+2 by norm_num, add_mul, one_mul]))
    refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans
      ((mul_le_mul' hB (lintegral_mono hPoint)).trans ?_)
    rw [one_mul, lintegral_indicator hgood.compl, lintegral_const_mul _ hv]
    exact mul_le_mul' le_rfl htail

/-- The constant quadratic contact is the unit test of the quantitative
signed contact comparison. -/
theorem wardQuadraticContact_winding_le
    (T R κ κ' : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R) (hκ : 0 ≤ κ) (hκ' : κ < κ')
    (U V : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) < ⊤)
    (hV : (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂V.variation) < ⊤) :
    ‖nativePositionQuadraticContact (nativePositionTrimGeometryT T R hR) U -
      nativePositionQuadraticContact nativePositionTrimGeometryP V‖ₑ ≤
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U-V).variation) +
      3 * (ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) *
        ∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂V.variation) := by
  rw [nativePositionQuadraticContact_torus_eq, nativePositionQuadraticContact_plane_eq]
  exact wardQuadraticContactTest_winding_le T R κ κ' hR hκ hκ' U V
    (fun _ => 1) measurable_const (by simp) hU hV

/-- Paying the outgoing derivative unit leaves a uniform winding bound
for either component of the quadratic slope contact. -/
theorem wardQuadraticSlopeContact_scaledWinding_le
    (T R κ κ' : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R) (hκ : 0 ≤ κ) (hκ' : κ < κ')
    (U V : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (a : Fin 2)
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) < ⊤)
    (hV : (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂V.variation) < ⊤) :
    ‖R • (nativePositionQuadraticSlopeContact (nativePositionTrimGeometryT T R hR) U a -
      nativePositionQuadraticSlopeContact nativePositionTrimGeometryP V a)‖ₑ ≤
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U-V).variation) +
      3 * (ENNReal.ofReal (Real.exp (-2*(κ'-κ)*Real.sqrt (R*(T/4)))) *
        ∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂V.variation) := by
  let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let pin : Fin 2 ⊕ Fin 0 := .inl 0
  let slot : Fin 2 ⊕ Fin 0 := .inl 1
  let test (y : ℝ × ℝ) : ℂ := (nativePositionQuadraticComponent y a : ℂ)
  have hMeas : Measurable test := by
    fin_cases a
    · exact Complex.measurable_ofReal.comp measurable_fst
    · exact Complex.measurable_ofReal.comp measurable_snd
  have hNorm (y : ℝ × ℝ) : ‖test y‖ ≤ ‖y‖ := norm_nativePositionQuadraticComponent_le y a
  have hScale (y : ℝ × ℝ) : test (R • y) = R • test y := by
    fin_cases a <;> simp [test, nativePositionQuadraticComponent, Complex.real_smul, smul_eq_mul]
  have hI : V.Integrable (fun x : X => test (x slot-x pin)) := by
    refine ⟨(hMeas.comp ((measurable_pi_apply slot).sub (measurable_pi_apply pin))).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr ?_⟩
    let W (x : X) := referencePlanar_steinerWeight κ' (R • x)
    have hW : Measurable W := (referencePlanar_steinerWeight_measurable κ').comp (measurable_const_smul R)
    have hκ₀ : 0 ≤ κ' := hκ.trans hκ'.le
    have hD (x : X) : ‖test (x slot-x pin)‖ₑ ≤ ENNReal.ofReal R⁻¹*W x := by
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal ((hNorm _).trans
        (norm_sub_le_inv_mul_steinerWeight_zero hR x pin slot))).trans ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hR.le), ENNReal.ofReal_toReal
        (show referencePlanar_steinerWeight 0 (R • x) ≠ ⊤ from ENNReal.ofReal_ne_top)]
      exact mul_le_mul' le_rfl (referencePlanar_steinerWeight_mono_parameter κ' 0 hκ₀ _)
    refine (lintegral_mono hD).trans_lt ?_
    rw [lintegral_const_mul _ hW]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV
  have h := wardQuadraticContactTest_winding_le T R κ κ' hR hκ hκ' U V test hMeas
    (fun y => (hNorm y).trans (le_add_of_nonneg_left zero_le_one)) hU hV
  let S := referenceUV_positiveWrap T pin
  let F (x : X) := test (nativeSquareQuadraticDisplacement T x)
  let G (x : X) := test (x slot-x pin)
  have hS (x : X) :
      S.piecewise (fun x => test (R • nativeSquareQuadraticDisplacement T x))
        (-(fun x => test (R • nativeSquareQuadraticDisplacement T x))) x =
      R • S.piecewise F (-F) x := by
    by_cases hx : x ∈ S <;> simp [F, Set.piecewise, hx, hScale]
  change ‖(∫ᵛ x, S.piecewise (fun x => test (R • nativeSquareQuadraticDisplacement T x))
      (-(fun x => test (R • nativeSquareQuadraticDisplacement T x))) x
      ∂[ContinuousLinearMap.mul ℝ ℂ; U]) -
    (∫ᵛ x, test (R • (x slot-x pin)) ∂[ContinuousLinearMap.mul ℝ ℂ; V])‖ₑ ≤ _ at h
  simp only [hS] at h
  simp only [hScale, VectorMeasure.integral_fun_smul, ← smul_sub] at h
  rw [nativePositionQuadraticSlopeContact_torus_eq, nativePositionQuadraticSlopeContact_plane_eq V a hI]
  simpa only [F, G, pin, slot, test, Function.comp_def, Pi.neg_apply, nativeSquareQuadraticDisplacement,
    referenceUV_wrapReanchor_wrapReanchor] using h

end TiltedIsing.Impl.RG.Weak51.WardMerger
