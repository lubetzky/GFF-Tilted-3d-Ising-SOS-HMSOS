-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Differentiation of the physical scalar-shell truncations

Theorem 5.34 [`thm:bulk-source-functional`]. Taylor readouts use separate derivative slots,
including when edge marks coincide.
-/

public section

open Filter Set Metric
open scoped Topology

namespace TiltedIsing.Impl.RG

private theorem norm_fderiv_apply_le_of_analyticOn_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 r)) (hM : ∀ x ∈ ball 0 r, ‖f x‖ ≤ M)
    {x : E} (hx : x ∈ ball 0 (r / 2)) (v : E) :
    ‖fderiv ℂ f x v‖ ≤ M / (r / (4 * (1 + ‖v‖))) := by
  let δ := r / (4 * (1 + ‖v‖))
  have hδ : 0 < δ := div_pos hr (by positivity)
  let line (t : ℂ) := x + t • v
  have hLine (t : ℂ) : HasFDerivAt line ((1 : ℂ →L[ℂ] ℂ).smulRight v) t := by
    simpa [line] using (((1 : ℂ →L[ℂ] ℂ).smulRight v).hasFDerivAt (x := t)).const_add x
  have hInside : MapsTo line (ball 0 (2 * δ)) (ball 0 r) := by
    intro t ht
    rw [mem_ball_zero_iff] at hx ht ⊢
    have hd : 0 < 4 * (1 + ‖v‖) := by positivity
    have hb : (2 * δ) * ‖v‖ ≤ r / 2 := by
      dsimp [δ]
      field_simp [hd.ne']
      nlinarith
    calc
      ‖line t‖ ≤ ‖x‖ + ‖t‖ * ‖v‖ := by
        simpa only [line, norm_smul] using norm_add_le x (t • v)
      _ < r := by linarith [mul_le_mul_of_nonneg_right ht.le (norm_nonneg v)]
  have hx' : x ∈ ball 0 r := by
    rw [mem_ball_zero_iff] at hx ⊢
    linarith
  have hDeriv : deriv (f ∘ line) 0 = fderiv ℂ f x v := by
    have h0 : line 0 = x := by simp [line]
    have hd := (h0.symm ▸ (hf x hx').differentiableAt.hasFDerivAt :
      HasFDerivAt f (fderiv ℂ f x) (line 0)).comp 0 (hLine 0)
    have h := congrArg (fun C : ℂ →L[ℂ] ℂ => C 1) hd.fderiv
    change deriv (f ∘ line) 0 =
      (fderiv ℂ f x).comp ((1 : ℂ →L[ℂ] ℂ).smulRight v) 1 at h
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_apply, one_smul] using h
  have hDiff : DifferentiableOn ℂ (f ∘ line) (ball 0 (2 * δ)) := by
    intro t ht
    exact ((hf _ (hInside ht)).differentiableAt.comp t (hLine t).differentiableAt).differentiableWithinAt
  have hSub : closedBall (0 : ℂ) δ ⊆ ball 0 (2 * δ) := closedBall_subset_ball (by linarith)
  rw [← hDeriv, ← Complex.cderiv_eq_deriv isOpen_ball hDiff hδ hSub]
  exact Complex.norm_cderiv_le hδ fun t ht =>
    hM _ (hInside (hSub (sphere_subset_closedBall ht)))

private theorem iteratedFDeriv_uniformOn_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℕ → E → ℂ} {f : E → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : ∀ j, AnalyticOnNhd ℂ (F j) (ball 0 r))
    (hf : AnalyticOnNhd ℂ f (ball 0 r))
    (h : TendstoUniformlyOn F f atTop (ball 0 r)) :
    ∀ m (v : Fin m → E),
      TendstoUniformlyOn (fun j x => iteratedFDeriv ℂ m (F j) x v)
        (fun x => iteratedFDeriv ℂ m f x v) atTop (ball 0 (r / 2 ^ m)) := by
  intro m
  induction m with
  | zero =>
      intro v
      simpa only [pow_zero, div_one, iteratedFDeriv_zero_apply] using h
  | succ m ih =>
      intro v
      let s := r / 2 ^ m
      have hs : 0 < s := div_pos hr (by positivity)
      have hSub : ball (0 : E) s ⊆ ball 0 r :=
        ball_subset_ball (div_le_self hr.le (one_le_pow₀ (by norm_num)))
      let G (j : ℕ) (x : E) := iteratedFDeriv ℂ m (F j) x (Fin.tail v)
      let g (x : E) := iteratedFDeriv ℂ m f x (Fin.tail v)
      have hG (j) : AnalyticOnNhd ℂ (G j) (ball 0 s) :=
        (ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => E) ℂ (Fin.tail v)).comp_analyticOnNhd
          (((hF j).mono hSub).iteratedFDeriv m)
      have hg : AnalyticOnNhd ℂ g (ball 0 s) :=
        (ContinuousMultilinearMap.apply ℂ (fun _ : Fin m => E) ℂ (Fin.tail v)).comp_analyticOnNhd
          ((hf.mono hSub).iteratedFDeriv m)
      have hu : TendstoUniformlyOn G g atTop (ball 0 s) := ih (Fin.tail v)
      rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
      intro ε hε
      let δ := s / (4 * (1 + ‖v 0‖))
      have hδ : 0 < δ := div_pos hs (by positivity)
      filter_upwards [hu (ε * δ / 2) (by positivity)] with j hj x hx
      have hx' : x ∈ ball (0 : E) (s / 2) := by
        simpa only [s, pow_succ, div_div] using hx
      have hxS : x ∈ ball (0 : E) s := ball_subset_ball (show s / 2 ≤ s by linarith) hx'
      have hxR := hSub hxS
      rw [dist_eq_norm, ((hf.iteratedFDeriv m) x hxR).differentiableAt.iteratedFDeriv_succ_apply_left',
        (((hF j).iteratedFDeriv m) x hxR).differentiableAt.iteratedFDeriv_succ_apply_left']
      change ‖fderiv ℂ g x (v 0) - fderiv ℂ (G j) x (v 0)‖ < ε
      rw [← sub_apply,
        ← fderiv_sub ((hg x hxS).differentiableAt) ((hG j x hxS).differentiableAt)]
      have hNorm := norm_fderiv_apply_le_of_analyticOn_ball hs (hg.sub (hG j))
        (fun y hy => by simpa only [Pi.sub_apply, ← dist_eq_norm] using (hj y hy).le) hx' (v 0)
      exact hNorm.trans_lt (show (ε * δ / 2) / δ < ε from
        (div_lt_iff₀ hδ).2 (by nlinarith [mul_pos hε hδ]))

/-- Derivatives of the finite physical truncations converge to the
physical derivative, given analyticity of the finite truncations on
the disc of the uniform remainder estimate. -/
theorem coefficientRgSourceTruncation_derivative_tendsto_of_analytic
    {F : Finset CoefficientRgEdge} (S : CoefficientRgFiniteSourceFunctional F)
    (hA : ∀ J, AnalyticOnNhd ℂ
      (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J) (ball 0 S.smallerRadius))
    (m : ℕ) (v : Fin m → CoefficientRgFiniteSource F) :
    Tendsto (fun J => iteratedFDeriv ℂ m
      (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J) 0 v)
      atTop (𝓝 (iteratedFDeriv ℂ m S.limit 0 v)) := by
  have hU : TendstoUniformlyOn
      (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm)
      S.limit atTop (ball 0 S.smallerRadius) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let q : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
    have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hT := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ q by positivity) hq).const_mul
      S.tailConstant
    filter_upwards [hT.eventually_lt_const (by simpa using hε)] with J hJ x hx
    rw [dist_eq_norm]
    have he : q ^ J = (2 : ℝ) ^ (-(3 : ℝ) * (J : ℝ) / 4) := by
      dsimp [q]
      rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      ring
    rw [he] at hJ
    exact (S.infrared_tail x (mem_ball_zero_iff.mp hx).le J).trans_lt hJ
  have hLim : AnalyticOnNhd ℂ S.limit (ball 0 S.smallerRadius) :=
    S.analytic.mono fun x hx => (mem_ball_zero_iff.mp hx).trans S.smallerRadius_lt
  exact (iteratedFDeriv_uniformOn_ball S.smallerRadius_pos hA hLim hU m v).tendsto_at
    (mem_ball_self (div_pos S.smallerRadius_pos (by positivity)))

/-- The coefficient added by one physical shell is the difference
of the adjacent source-truncation derivatives. -/
theorem coefficientRgSourceTruncation_derivative_succ
    {F : Finset CoefficientRgEdge} (S : CoefficientRgFiniteSourceFunctional F)
    (hA : ∀ J, AnalyticOnNhd ℂ
      (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J) (ball 0 S.smallerRadius))
    (m J : ℕ) (v : Fin m → CoefficientRgFiniteSource F) :
    iteratedFDeriv ℂ m (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm (J+1)) 0 v -
      iteratedFDeriv ℂ m (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J) 0 v =
      iteratedFDeriv ℂ m (S.scaleTerm J) 0 v := by
  let T := coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm
  have hEq : T (J+1) - T J = S.scaleTerm J := by
    funext x
    simp [T, coefficientRgSourceTruncation, Finset.sum_range_succ]
  rw [← hEq]
  have h0 := mem_ball_self (x := (0 : CoefficientRgFiniteSource F)) S.smallerRadius_pos
  have he := iteratedFDeriv_sub_apply (i := m) ((hA (J+1)) 0 h0).contDiffAt
    ((hA J) 0 h0).contDiffAt
  exact (congrArg (fun A => A v) he).symm

/-- When the difference of the actual shell derivatives is summable,
the physical derivative difference is its sum plus the ultraviolet
difference. This applies to separate point marks and to tested marks. -/
theorem coefficientRgSourceDerivative_sub_eq_of_summable_shells
    {F G : Finset CoefficientRgEdge}
    (S : CoefficientRgFiniteSourceFunctional F) (R : CoefficientRgFiniteSourceFunctional G)
    (hS : ∀ J, AnalyticOnNhd ℂ
      (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J) (ball 0 S.smallerRadius))
    (hR : ∀ J, AnalyticOnNhd ℂ
      (coefficientRgSourceTruncation G R.ultraviolet R.scaleTerm J) (ball 0 R.smallerRadius))
    (m : ℕ) (v : Fin m → CoefficientRgFiniteSource F) (w : Fin m → CoefficientRgFiniteSource G) :
    let Δ j := iteratedFDeriv ℂ m (S.scaleTerm j) 0 v -
      iteratedFDeriv ℂ m (R.scaleTerm j) 0 w
    Summable Δ →
    iteratedFDeriv ℂ m S.limit 0 v - iteratedFDeriv ℂ m R.limit 0 w =
      (iteratedFDeriv ℂ m S.ultraviolet 0 v - iteratedFDeriv ℂ m R.ultraviolet 0 w) + ∑' j, Δ j := by
  intro Δ hΔ
  let TS J := iteratedFDeriv ℂ m
    (coefficientRgSourceTruncation F S.ultraviolet S.scaleTerm J) 0 v
  let TR J := iteratedFDeriv ℂ m
    (coefficientRgSourceTruncation G R.ultraviolet R.scaleTerm J) 0 w
  let UV := iteratedFDeriv ℂ m S.ultraviolet 0 v - iteratedFDeriv ℂ m R.ultraviolet 0 w
  have hStep j : Δ j = (TS (j+1) - TR (j+1)) - (TS j - TR j) := by
    change iteratedFDeriv ℂ m (S.scaleTerm j) 0 v -
      iteratedFDeriv ℂ m (R.scaleTerm j) 0 w = _
    rw [← coefficientRgSourceTruncation_derivative_succ S hS m j v,
      ← coefficientRgSourceTruncation_derivative_succ R hR m j w]
    dsimp [TS, TR]
    ring
  have hZero {H} (W : CoefficientRgFiniteSourceFunctional H) :
      coefficientRgSourceTruncation H W.ultraviolet W.scaleTerm 0 = W.ultraviolet := by
    funext x
    simp [coefficientRgSourceTruncation]
  have h0 : TS 0 - TR 0 = UV := by
    dsimp [TS, TR, UV]
    rw [hZero S, hZero R]
  have hSum (J : ℕ) : UV + (∑ j ∈ Finset.range J, Δ j) = TS J - TR J := by
    simp_rw [hStep]
    let T (J : ℕ) := TS J - TR J
    change UV + (∑ j ∈ Finset.range J, (T (j+1) - T j)) = T J
    rw [Finset.sum_range_sub T]
    change UV + ((TS J - TR J) - (TS 0 - TR 0)) = TS J - TR J
    rw [h0]
    abel
  apply tendsto_nhds_unique
    ((coefficientRgSourceTruncation_derivative_tendsto_of_analytic S hS m v).sub
      (coefficientRgSourceTruncation_derivative_tendsto_of_analytic R hR m w))
  exact (hΔ.hasSum.tendsto_sum_nat.const_add UV).congr hSum

end TiltedIsing.Impl.RG
