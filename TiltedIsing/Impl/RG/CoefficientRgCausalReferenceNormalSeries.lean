-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePairingAnalytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic

/-! # Normal convergence from uniform absolute bounds on reference terms

Lemma 5.22 [`lem:reference-history-derivatives`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. Integrating each absolute term on the
same surrounding circle gives a summable majorant on the smaller disc.
This lets signed contractions with the actual scalar-dependent
propagator use the uniform tree bounds as they are stated.
-/

public section

open Metric Set MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Uniform bounds on finite absolute sums on a circle imply normal
convergence on the half-disc. The majorant is independent of the
scalar coordinate even if the given absolute estimates were pointwise. -/
theorem coefficientRgReference_normalMajorant_of_circle
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : I → ℂ → E) (c : ℂ) {r B : ℝ} (hr : 0 < r)
    (hf : ∀ i, DifferentiableOn ℂ (F i) (closedBall c r))
    (hb : ∀ w ∈ sphere c r, ∀ s : Finset I, ∑ i ∈ s, ‖F i w‖ ≤ B) :
    ∃ u : I → ℝ, Summable u ∧ (∑' i, u i) ≤ 2 * B ∧
      ∀ i w, w ∈ closedBall c (r / 2) → ‖F i w‖ ≤ u i := by
  let a (i : I) (θ : ℝ) := ‖F i (circleMap c r θ)‖
  let u (i : I) := (Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, a i θ
  have hp : 0 < Real.pi := Real.pi_pos
  have ha (i : I) : IntervalIntegrable (a i) volume 0 (2 * Real.pi) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ((hf i).continuousOn.comp (continuous_circleMap c r).continuousOn ?_).norm
    exact fun θ _ => sphere_subset_closedBall (circleMap_mem_sphere _ hr.le θ)
  have hun (i : I) : 0 ≤ u i := by
    refine mul_nonneg (inv_nonneg.mpr hp.le) (intervalIntegral.integral_nonneg (by positivity) ?_)
    exact fun θ _ => norm_nonneg _
  have hfin (s : Finset I) : ∑ i ∈ s, u i ≤ 2 * B := by
    dsimp only [u]
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum (fun i _ => ha i)]
    have hB : 0 ≤ B := by simpa using hb (circleMap c r 0) (circleMap_mem_sphere _ hr.le _) ∅
    have hs := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ => ∑ i ∈ s, a i θ) (a := 0) (b := 2 * Real.pi)
      (fun θ _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _))]
        exact hb _ (circleMap_mem_sphere _ hr.le _) s)
    rw [sub_zero, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)] at hs
    calc
      _ ≤ Real.pi⁻¹ * (B * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hs))
          (inv_nonneg.mpr hp.le)
      _ = 2 * B := by field_simp
  have hu := summable_of_sum_le hun hfin
  refine ⟨u, hu, hu.tsum_le_of_sum_le hfin, ?_⟩
  intro i w hw
  have hwr := mem_closedBall.mp hw
  have hw' : w ∈ ball c r := mem_ball.mpr (hwr.trans_lt (by linarith))
  have h := (hf i).circleIntegral_sub_inv_smul hw'
  let g (θ : ℝ) := deriv (circleMap c r) θ •
    (circleMap c r θ - w)⁻¹ • F i (circleMap c r θ)
  let b (θ : ℝ) := 2 * a i θ
  have hgb (θ : ℝ) : ‖g θ‖ ≤ b θ := by
    have ht := norm_sub_le (circleMap c r θ - w) (c - w)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm,
      mem_sphere.mp (circleMap_mem_sphere c hr.le θ),
      show ‖c - w‖ = dist w c by rw [dist_comm, dist_eq_norm]] at ht
    have hlow : r / 2 ≤ ‖circleMap c r θ - w‖ := by linarith
    have hquot : r * ‖circleMap c r θ - w‖⁻¹ ≤ 2 := by
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ ((half_pos hr).trans_le hlow)).mpr (by linarith)
    simpa [g, b, a, norm_smul, norm_inv, abs_of_pos hr, ← mul_assoc] using
      (mul_le_mul_of_nonneg_right hquot (norm_nonneg (F i (circleMap c r θ))))
  have hbint : IntervalIntegrable b volume 0 (2 * Real.pi) := (ha i).const_mul 2
  have hgcont : Continuous g := by
    have hd : Continuous (deriv (circleMap c r)) := by
      rw [show deriv (circleMap c r) = fun θ => circleMap 0 r θ * Complex.I from
        funext (deriv_circleMap c r)]
      exact (continuous_circleMap 0 r).mul_const Complex.I
    exact hd.smul ((continuous_circleMap_inv hw').smul
      ((hf i).continuousOn.comp_continuous (continuous_circleMap _ _) (fun θ =>
        sphere_subset_closedBall (circleMap_mem_sphere _ hr.le _))))
  have hgint : IntervalIntegrable (fun θ => ‖g θ‖) volume 0 (2 * Real.pi) :=
    hgcont.norm.intervalIntegrable _ _
  have hi := (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      (f := g)).trans
    (intervalIntegral.integral_mono_on Real.two_pi_pos.le hgint hbint (fun θ _ => hgb θ))
  change (∫ θ in 0..2 * Real.pi, g θ) = (2 * Real.pi * Complex.I : ℂ) • F i w at h
  rw [h, norm_smul] at hi
  simp only [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    Complex.norm_I, mul_one, b, intervalIntegral.integral_const_mul] at hi
  unfold u
  rw [mul_comm (Real.pi)⁻¹, ← div_eq_mul_inv]
  exact (le_div_iff₀ hp).mpr (by nlinarith)

/-- A common bound for finite absolute sums is sufficient for an
analytic signed series on the smaller scalar disc. -/
theorem coefficientRgReference_series_analytic_of_circle
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F : I → ℂ → E) (c : ℂ) {r B : ℝ} (hr : 0 < r)
    (hf : ∀ i, DifferentiableOn ℂ (F i) (closedBall c r))
    (hb : ∀ w ∈ sphere c r, ∀ s : Finset I, ∑ i ∈ s, ‖F i w‖ ≤ B) :
    AnalyticOnNhd ℂ (fun w => ∑' i, F i w) (ball c (r / 2)) := by
  obtain ⟨u, hu, _, hbound⟩ := coefficientRgReference_normalMajorant_of_circle F c hr hf hb
  exact (Complex.differentiableOn_tsum_of_summable_norm hu
    (fun i => (hf i).mono (fun w hw => mem_closedBall.mpr
      ((mem_ball.mp hw).le.trans (by linarith)))) isOpen_ball
    (fun i w hw => hbound i w (ball_subset_closedBall hw))).analyticOnNhd isOpen_ball

/-- The weighted spatial line of the actual pure reference pairing is
analytic in the absolute-summation norm. Its Banach derivative is the
weighted line of the differentiated Fourier multiplier. The scalar
disc is independent of the displacement and jet indices. -/
theorem criticalComplexReferencePairing_analytic_weightedLine_of_shellControl
    (D : AdaptedInfraredCutoffData) (k : ℕ) (l m : JetLeg)
    {κ c₁ cΓ : ℝ} {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ + r < 1)
    (S : ∀ u ∈ sphere z r, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
      κ (infraredScale D.shell k) c₁ cΓ)) :
    let W (x : ℤ × ℤ) := jetKernelOneStepLineWeight κ (infraredScale D.shell k) x
    ∃ P : ℂ → lp (fun _ : ℤ × ℤ => ℂ) 1,
      AnalyticOnNhd ℂ P (ball z (r / 2)) ∧
      ∀ u ∈ ball z (r / 2), ∀ x,
        P u x = (W x : ℂ) *
          (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k)).value (l, x) (m, 0) ∧
        deriv P u x = (W x : ℂ) *
          (sourceRGShellPairing D (criticalComplexReferenceScalarMark D k u)).value (l, x) (m, 0) := by
  classical
  intro W
  let G (x : ℤ × ℤ) (u : ℂ) :=
    (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k)).value (l, x) (m, 0)
  let L (x : ℤ × ℤ) := lp.singleContinuousLinearMap ℂ (fun _ : ℤ × ℤ => ℂ) 1 x
  let F (x : ℤ × ℤ) (u : ℂ) := L x ((W x : ℂ) * G x u)
  have hdom {u : ℂ} (hu : u ∈ closedBall z r) : ‖u‖ < 1 := by
    have h := (norm_add_le (u - z) z)
    rw [sub_add_cancel] at h
    have hd : ‖u - z‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hu
    linarith only [h, hd, hz]
  have hF (x : ℤ × ℤ) : DifferentiableOn ℂ (F x) (closedBall z r) := by
    intro u hu
    have hg := criticalComplexReferencePairing_hasDerivAt D k (l, x) (m, 0) (hdom hu)
    exact ((L x).hasFDerivAt.comp_hasDerivAt u
      (hg.const_mul (W x : ℂ))).differentiableAt.differentiableWithinAt
  have hW (x : ℤ × ℤ) : 0 ≤ W x := by unfold W jetKernelOneStepLineWeight; positivity
  have hnorm (x : ℤ × ℤ) (u : ℂ) : ‖F x u‖ = ‖G x u‖ * W x := by
    simp [F, L, lp.norm_single one_pos, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hW x), mul_comm]
  have hB (u : ℂ) (hu : u ∈ sphere z r) (s : Finset (ℤ × ℤ)) :
      ∑ x ∈ s, ‖F x u‖ ≤ c₁ * infraredScale D.shell k ^ (l.2.order + m.2.order) /
        infraredScale D.shell k := by
    obtain ⟨T⟩ := S u hu
    simp_rw [hnorm]
    exact ((T.line_summable l m).sum_le_tsum s
      (fun x _ => mul_nonneg (norm_nonneg _) (hW x))).trans (T.line_bound l m)
  obtain ⟨a, ha, _, haF⟩ := coefficientRgReference_normalMajorant_of_circle F z hr hF hB
  let P (u : ℂ) := ∑' x, F x u
  have hP := coefficientRgReference_series_analytic_of_circle F z hr hF hB
  refine ⟨P, hP, ?_⟩
  have hval (u : ℂ) (hu : u ∈ ball z (r / 2)) (x : ℤ × ℤ) :
      P u x = (W x : ℂ) * G x u := by
    let E := lp.evalCLM ℂ (fun _ : ℤ × ℤ => ℂ) 1 x
    have hs : Summable (fun y => ‖F y u‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => haF y u (ball_subset_closedBall hu)) ha
    change E (∑' y, F y u) = _
    rw [E.map_tsum hs.of_norm, tsum_eq_single x]
    · change (lp.single 1 x ((W x : ℂ) * G x u) : lp (fun _ : ℤ × ℤ => ℂ) 1) x = _
      exact lp.single_apply_self _ _ _
    · intro y hy
      change (lp.single 1 y ((W y : ℂ) * G y u) : lp (fun _ : ℤ × ℤ => ℂ) 1) x = 0
      exact lp.single_apply_ne _ _ _ (Ne.symm hy)
  intro u hu x
  refine ⟨hval u hu x, ?_⟩
  let E := lp.evalCLM ℂ (fun _ : ℤ × ℤ => ℂ) 1 x
  have hE := E.hasFDerivAt.comp_hasDerivAt u (hP u hu).differentiableAt.hasDerivAt
  have hg := criticalComplexReferencePairing_hasDerivAt D k (l, x) (m, 0)
    (hdom (mem_closedBall.mpr ((mem_ball.mp hu).le.trans (by linarith))))
  exact hE.unique ((hg.const_mul (W x : ℂ)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hu) (fun v hv => hval v hv x)))

end TiltedIsing.Impl.RG
