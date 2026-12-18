-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceCauchy
public import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic

/-! # Real reference history bounds from marked complex prefixes -/

public section

namespace TiltedIsing.Impl.RG

open Set Metric

/-- The actual complex quartic beta on the causal prefix. The scalar is
computed by the pure reference recursion before reading the normalized
quartic (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def coefficientRgComplexReferencePrefixBeta
    (D : AdaptedInfraredCutoffData) (j : ℕ) (v : Fin (j + 1) → ℂ) : ℂ :=
  let l := criticalExtendComplexPrefix v
  criticalComplexPrescribedReferenceBeta D l (criticalComplexScalarHistory D l) j

private noncomputable def realPrefixToComplex (j : ℕ) : (Fin (j + 1) → ℝ) →L[ℝ] (Fin (j + 1) → ℂ) :=
  ContinuousLinearMap.pi fun k => Complex.ofRealCLM.comp (ContinuousLinearMap.proj k)

private theorem realPrefixToComplex_norm (j : ℕ) (v : Fin (j + 1) → ℝ) :
    ‖realPrefixToComplex j v‖ = ‖v‖ := by
  simp only [Pi.norm_def, realPrefixToComplex, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    Complex.nnnorm_real]

private theorem realPrefixToComplex_single (j : ℕ) (k : Fin (j + 1)) :
    realPrefixToComplex j (Pi.single k 1) = Pi.single k 1 := by
  ext i : 1
  simp only [realPrefixToComplex, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply]
  by_cases h : i = k
  · simp [h]
  · simp [h]

private theorem referencePrefix_realDeriv
    {j : ℕ} (f : (Fin (j + 1) → ℝ) → ℝ) (F : (Fin (j + 1) → ℂ) → ℂ)
    {e : ℝ} (he : 0 < e)
    (hana : AnalyticOnNhd ℂ F (ball 0 (4 * e)))
    (hreal : ∀ v, ‖v‖ < 3 * e → f v = (F (fun i => (v i : ℂ))).re)
    (v : Fin (j + 1) → ℝ) (hv : ‖v‖ ≤ 2 * e) :
    DifferentiableAt ℝ f v ∧
      ∀ k, fderiv ℝ f v (Pi.single k 1) =
        (fderiv ℂ F (realPrefixToComplex j v) (Pi.single k 1)).re := by
  let I := realPrefixToComplex j
  have hF := (hana (I v) (mem_ball_zero_iff.mpr (by
    rw [realPrefixToComplex_norm]; linarith))).differentiableAt.hasFDerivAt
  have hcomp := Complex.reCLM.hasFDerivAt.comp v
    ((hF.restrictScalars ℝ).comp v I.hasFDerivAt)
  have hEq : f =ᶠ[nhds v] fun w => (F (I w)).re := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (show ‖v‖ < 3 * e by linarith))]
      with w hw
    exact hreal w (mem_ball_zero_iff.mp hw)
  have hd := hcomp.congr_of_eventuallyEq hEq
  exact ⟨hd.differentiableAt, fun k => by
    rw [hd.fderiv]
    change (fderiv ℂ F (I v) (I (Pi.single k 1))).re = _
    rw [realPrefixToComplex_single]⟩

private theorem referencePrefix_diagonalDeriv
    {j : ℕ} (f : (Fin (j + 1) → ℝ) → ℝ) (t : ℝ)
    (h : DifferentiableAt ℝ f (fun _ => t)) :
    HasDerivAt (fun x => f (fun _ => x))
      (∑ k : Fin (j + 1), fderiv ℝ f (fun _ => t) (Pi.single k 1)) t := by
  have hline : HasDerivAt (fun (x : ℝ) (_ : Fin (j + 1)) => x) (fun _ => 1) t :=
    hasDerivAt_pi.mpr fun _ => hasDerivAt_id' t
  have hsum : (fun _ : Fin (j + 1) => (1 : ℝ)) = ∑ k : Fin (j + 1), Pi.single k 1 := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hd := h.hasFDerivAt.comp_hasDerivAt t hline
  have hr : fderiv ℝ f (fun _ => t) (fun _ => 1) =
      ∑ k : Fin (j + 1), fderiv ℝ f (fun _ => t) (Pi.single k 1) := by
    conv_lhs => arg 2; rw [hsum]
    rw [map_sum]
  rw [hr] at hd
  exact hd

private theorem referenceDiagonal_deriv_le_weighted
    (φ : ℝ → ℝ) (j : ℕ) {e C L : ℝ} (he : 0 < e) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hdiff : ∀ t, |t| ≤ 2 * e → DifferentiableAt ℝ φ t)
    (hLip : ∀ t t', |t| ≤ 2 * e → |t'| ≤ 2 * e →
      |deriv φ t' - deriv φ t| ≤ L * |t' - t|)
    (hc : ∀ t, |t| ≤ 2 * e →
      |φ t| ≤ C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)))
    {t : ℝ} (ht : |t| ≤ e) :
    |deriv φ t| ≤ (5 * C + L) * e * criticalTailRatio ^ j := by
  let τ := (2 : ℝ) ^ (-(1 / 4 : ℝ) * (j : ℝ))
  have hτ : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
  have hτ₁ : τ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg j))
  have hτ₂ : τ ^ 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)) := by
    dsimp only [τ]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have hb := coefficientRgReferenceDiagonal_deriv_le_of_realCancellation φ he hτ hτ₁ hC hL
    hdiff hLip (fun x hx => by rw [hτ₂]; exact hc x hx) ht
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [criticalTailRatio_pow_eq]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  norm_num [τ, criticalHistoryExponent]
  nlinarith [Nat.cast_nonneg (α := ℝ) j]

private theorem referencePrefix_derivativeBounds_of_complexMarks
    {j : ℕ} (f : (Fin (j + 1) → ℝ) → ℝ) (F : (Fin (j + 1) → ℂ) → ℂ)
    {e A θ : ℝ} (he : 0 < e)
    (hana : AnalyticOnNhd ℂ F (ball 0 (4 * e)))
    (hreal : ∀ v, ‖v‖ < 3 * e → f v = (F (fun i => (v i : ℂ))).re)
    (hmark : ∀ v, ‖v‖ ≤ 3 * e → ∀ k : Fin (j + 1),
      ‖fderiv ℂ F v (Pi.single k 1)‖ ≤ A * θ ^ (j - k.val) * e) :
    (∀ v, ‖v‖ ≤ 2 * e → DifferentiableAt ℝ f v) ∧
    (∀ v, ‖v‖ ≤ e → ∀ k : Fin (j + 1),
      |fderiv ℝ f v (Pi.single k 1)| ≤ A * e * θ ^ (j - k.val)) ∧
    (∀ v v', ‖v‖ ≤ 2 * e → ‖v'‖ ≤ 2 * e → ∀ k : Fin (j + 1),
      |fderiv ℝ f v' (Pi.single k 1) - fderiv ℝ f v (Pi.single k 1)| ≤
        A * θ ^ (j - k.val) * ‖v' - v‖) := by
  let I := realPrefixToComplex j
  have hd (v : Fin (j + 1) → ℝ) (hv : ‖v‖ ≤ 2 * e) :=
    referencePrefix_realDeriv f F he hana hreal v hv
  refine ⟨fun v hv => (hd v hv).1, ?_, ?_⟩
  · intro v hv k
    have hv' := hv.trans (show e ≤ 2 * e by linarith)
    rw [(hd v hv').2 k, mul_right_comm A]
    exact (Complex.abs_re_le_norm _).trans (hmark _ (by rw [realPrefixToComplex_norm]; linarith) k)
  · intro v v' hv hv' k
    let g (x : Fin (j + 1) → ℂ) := fderiv ℂ F x (Pi.single k 1)
    let ev : (((Fin (j + 1) → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ) :=
      ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)
    have hg : AnalyticOnNhd ℂ g (ball 0 (4 * e)) := ev.comp_analyticOnNhd hana.fderiv
    rw [(hd v' hv').2 k, (hd v hv).2 k, ← Complex.sub_re]
    have h := coefficientRgReferenceMark_sub_le_of_complexBound g he hg (fun x hx => hmark x hx k)
      (u := I v) (v := I v') (mem_closedBall_zero_iff.mpr (by rwa [realPrefixToComplex_norm]))
      (mem_closedBall_zero_iff.mpr (by rwa [realPrefixToComplex_norm]))
    rw [← map_sub, realPrefixToComplex_norm] at h
    exact (Complex.abs_re_le_norm _).trans h

private theorem referencePrefix_diagonal_difference_of_realCancellation
    {j : ℕ} (f : (Fin (j + 1) → ℝ) → ℝ) {e θ A C : ℝ}
    (he : 0 < e) (hθ : 0 ≤ θ) (hθ₁ : θ < 1) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hdiff : ∀ v, ‖v‖ ≤ 2 * e → DifferentiableAt ℝ f v)
    (hmixed : ∀ v v', ‖v‖ ≤ 2 * e → ‖v'‖ ≤ 2 * e → ∀ k : Fin (j + 1),
      |fderiv ℝ f v' (Pi.single k 1) - fderiv ℝ f v (Pi.single k 1)| ≤
        A * θ ^ (j - k.val) * ‖v' - v‖)
    (hcancel : ∀ t : ℝ, |t| ≤ 2 * e →
      |f (fun _ => t)| ≤ C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)))
    (t t' : ℝ) (ht : |t| ≤ e) (ht' : |t'| ≤ e) :
    |f (fun _ => t') - f (fun _ => t)| ≤
      (5 * C + A * (1 - θ)⁻¹) * e * criticalTailRatio ^ j * |t' - t| := by
  let φ (x : ℝ) := f (fun _ => x)
  have hφ (x : ℝ) (hx : |x| ≤ 2 * e) :=
    referencePrefix_diagonalDeriv f x (hdiff _ (by simpa [Real.norm_eq_abs] using hx))
  have hdiagLip (x y : ℝ) (hx : |x| ≤ 2 * e) (hy : |y| ≤ 2 * e) :
      |deriv φ y - deriv φ x| ≤ (A * (1 - θ)⁻¹) * |y - x| := by
    rw [(hφ y hy).deriv, (hφ x hx).deriv, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ =>
      hmixed (fun _ => x) (fun _ => y) (by simpa [Real.norm_eq_abs] using hx)
        (by simpa [Real.norm_eq_abs] using hy) k).trans ?_)
    simp only [Pi.sub_def, pi_norm_const, Real.norm_eq_abs]
    rw [show (∑ k : Fin (j + 1), A * θ ^ (j - k.val) * |y - x|) =
        (A * |y - x|) * ∑ k : Fin (j + 1), θ ^ (j - k.val) by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring,
      Fin.sum_univ_eq_sum_range (fun k => θ ^ (j - k))]
    have hs : ∑ i ∈ Finset.range (j + 1), θ ^ (j - i) ≤ (1 - θ)⁻¹ := by
      simpa using criticalBeta_memory_sum_le hθ zero_lt_one hθ₁ j
    calc
      _ ≤ (A * |y - x|) * (1 - θ)⁻¹ :=
        mul_le_mul_of_nonneg_left hs (mul_nonneg hA (abs_nonneg (y - x)))
      _ = _ := by ring
  have hφderiv (x : ℝ) (hx : |x| ≤ e) : |deriv φ x| ≤ (5 * C + A * (1 - θ)⁻¹) * e * criticalTailRatio ^ j :=
    referenceDiagonal_deriv_le_weighted φ j he hC
      (mul_nonneg hA (inv_nonneg.mpr (sub_nonneg.mpr hθ₁.le)))
      (fun t ht => (hφ t ht).differentiableAt) hdiagLip
      hcancel hx
  have h := (convex_closedBall (0 : ℝ) e).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hφ x ((mem_closedBall_zero_iff.mp hx).trans (by linarith))).differentiableAt)
    (fun x hx => by
      have hx' : |x| ≤ e := by simpa only [Real.norm_eq_abs] using mem_closedBall_zero_iff.mp hx
      simpa only [Real.norm_eq_abs] using hφderiv x hx')
    (mem_closedBall_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using ht))
    (mem_closedBall_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using ht'))
  simpa only [Real.norm_eq_abs] using h

/-- The marked first derivative bound on the complex prefix gives the
real first and mixed bounds on the smaller ball. Real constant-history
cancellation then supplies the remaining diagonal estimate of the
reference telescope (§5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgCausalReferenceBeta_difference_of_complexMarks
    (D : AdaptedInfraredCutoffData) (initial : Fin 2 → (ℝ × ℝ) → ℂ) (j : ℕ)
    (F : (Fin (j + 1) → ℂ) → ℂ)
    {e r θ A C : ℝ} (he : 0 < e) (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hθr : θ < criticalTailRatio)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hana : AnalyticOnNhd ℂ F (ball 0 (4 * e)))
    (hreal : ∀ v : Fin (j + 1) → ℝ, ‖v‖ < 3 * e →
      coefficientRgCausalReferencePrefixBeta D initial j v = (F (fun i => (v i : ℂ))).re)
    (hmark : ∀ v, ‖v‖ ≤ 3 * e → ∀ k : Fin (j + 1),
      ‖fderiv ℂ F v (Pi.single k 1)‖ ≤ A * θ ^ (j - k.val) * e)
    (hcancel : ∀ t : ℝ, |t| ≤ 2 * e →
      |sourceCausalReferenceBeta D initial (fun _ => t) j| ≤
        C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)))
    {H H' : SourceCriticalHistory}
    (hH : SourceCriticalHistorySmall H e r) (hH' : SourceCriticalHistorySmall H' e r)
    (h₀ : H.lambda 0 = H'.lambda 0) :
    let c := criticalFlowHistoryDecayConstant
    let E := 5 * C + A * (1 - θ)⁻¹
    criticalFlowHistoryWeight j *
      |sourceCausalReferenceBeta D initial H'.lambda j -
        sourceCausalReferenceBeta D initial H.lambda j| ≤
      ((A * c + A * c ^ 2) * (1 - θ / criticalTailRatio)⁻¹ + E * c) *
        e * (sourceCriticalHistoryDistance H H').toReal := by
  intro c E
  let f := coefficientRgCausalReferencePrefixBeta D initial j
  obtain ⟨hdiff, hfirst, hmixed⟩ := referencePrefix_derivativeBounds_of_complexMarks f F he hana hreal hmark
  have hθ₁ : θ < 1 := hθr.trans criticalTailRatio_lt_one
  have hE : 0 ≤ E := add_nonneg (mul_nonneg (by norm_num) hC)
    (mul_nonneg hA (inv_nonneg.mpr (sub_nonneg.mpr hθ₁.le)))
  have hCancelPrefix (t : ℝ) (ht : |t| ≤ 2 * e) :
      |f (fun _ => t)| ≤ C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)) := by
    change |coefficientRgCausalReferencePrefixBeta D initial j (fun _ => t)| ≤ _
    rw [coefficientRgCausalReferencePrefixBeta_eq D initial j (fun _ => t)]
    exact hcancel t ht
  apply coefficientRgCausalReferenceBeta_difference_of_prefixDerivatives D initial j hr hθ hθr hA hA hE hH hH' h₀
  · intro v hv
    exact hdiff v ((mem_closedBall_zero_iff.mp hv).trans (by linarith))
  · exact fun v hv => hfirst v (mem_closedBall_zero_iff.mp hv)
  · intro v hv v' hv'
    exact hmixed v v' ((mem_closedBall_zero_iff.mp hv).trans (by linarith))
      ((mem_closedBall_zero_iff.mp hv').trans (by linarith))
  · exact referencePrefix_diagonal_difference_of_realCancellation f he hθ hθ₁ hA hC hdiff hmixed hCancelPrefix

end TiltedIsing.Impl.RG
