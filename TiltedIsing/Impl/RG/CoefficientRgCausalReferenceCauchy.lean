-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceHistory
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! # Differentiating the real reference cancellation on a common history ball -/

public section

namespace TiltedIsing.Impl.RG

open Set Metric

/-- The Cauchy step of §5.4.2 [`sec:critical-flow`]. A bound on one complex coordinate
derivative controls its change on the smaller history ball. The cost is one
inverse radius, independent of the dimension of the history space. -/
theorem coefficientRgReferenceMark_sub_le_of_complexBound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : E → ℂ) {e B : ℝ} (he : 0 < e)
    (hg : AnalyticOnNhd ℂ g (ball 0 (4 * e)))
    (hB : ∀ v, ‖v‖ ≤ 3 * e → ‖g v‖ ≤ B * e)
    {u v : E} (hu : u ∈ closedBall 0 (2 * e)) (hv : v ∈ closedBall 0 (2 * e)) :
    ‖g v - g u‖ ≤ B * ‖v - u‖ := by
  let S : Set E := closedBall 0 (2 * e)
  have hdiff (w : E) (hw : w ∈ S) : DifferentiableAt ℂ g w := by
    exact (hg w (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hw).trans_lt (by linarith)))).differentiableAt
  have hderiv (w : E) (hw : w ∈ S) : ‖fderiv ℂ g w‖ ≤ B := by
    apply ContinuousLinearMap.opNorm_le_bound _ ?_ ?_
    · have h := hB 0 (by simpa using (show 0 ≤ 3 * e by positivity))
      exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h) he
    intro d
    by_cases hd : d = 0
    · simp [hd]
    have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let R := e / ‖d‖
    let l (z : ℂ) := w + z • d
    have hR : 0 < R := div_pos he hd'
    have hld (z : ℂ) : HasDerivAt l d z := by
      simpa only [l, one_smul] using ((hasDerivAt_id' z).smul_const d).const_add w
    have hl (z : ℂ) (hz : ‖z‖ ≤ R) : ‖l z‖ ≤ 3 * e := by
      calc
        _ ≤ ‖w‖ + ‖z‖ * ‖d‖ := by simpa only [l, norm_smul] using norm_add_le w (z • d)
        _ ≤ 2 * e + R * ‖d‖ :=
          add_le_add (mem_closedBall_zero_iff.mp hw) (mul_le_mul_of_nonneg_right hz hd'.le)
        _ = 3 * e := by dsimp [R]; rw [div_mul_cancel₀ _ hd'.ne']; ring
    have hC : DiffContOnCl ℂ (g ∘ l) (ball 0 R) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ hR.ne']
      intro z hz
      exact ((hg (l z) (mem_ball_zero_iff.mpr
        ((hl z (mem_closedBall_zero_iff.mp hz)).trans_lt (by linarith)))).differentiableAt.comp
          z (hld z).differentiableAt).differentiableWithinAt
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hC
      (fun z hz => hB _ (hl z (le_of_eq (by simpa [Metric.mem_sphere, dist_zero_right] using hz))))
    have hzero : l 0 = w := by simp [l]
    have hw' : HasFDerivAt g (fderiv ℂ g w) (l 0) := by
      rw [hzero]
      exact (hdiff w hw).hasFDerivAt
    have h0 := hw'.comp_hasDerivAt 0 (hld 0)
    rw [h0.deriv] at h
    exact h.trans_eq (by dsimp [R]; field_simp)
  exact (convex_closedBall 0 (2 * e)).norm_image_sub_le_of_norm_fderiv_le hdiff hderiv hu hv

/-- The real finite-difference step of §5.4.2 [`sec:critical-flow`]. A Lipschitz bound
on the derivative on the enlarged real interval gives the differentiated
cancellation at the square root of the original decay rate. -/
theorem coefficientRgReferenceDiagonal_deriv_le_of_realCancellation
    (f : ℝ → ℝ) {e τ C L : ℝ} (he : 0 < e) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hdiff : ∀ t, |t| ≤ 2 * e → DifferentiableAt ℝ f t)
    (hLip : ∀ t t', |t| ≤ 2 * e → |t'| ≤ 2 * e →
      |deriv f t' - deriv f t| ≤ L * |t' - t|)
    (hc : ∀ t, |t| ≤ 2 * e → |f t| ≤ C * |t| ^ 2 * τ ^ 2)
    {t : ℝ} (ht : |t| ≤ e) :
    |deriv f t| ≤ (5 * C + L) * e * τ := by
  let h := e * τ
  have hh : 0 < h := mul_pos he hτ
  have hhe : h ≤ e := mul_le_of_le_one_right he.le hτ₁
  have hdom (s : ℝ) (hs : s ∈ Icc t (t + h)) : |s| ≤ 2 * e := by
    refine (abs_le).2 ⟨?_, ?_⟩
    · linarith [(abs_le.mp ht).1, hs.1]
    · linarith [(abs_le.mp ht).2, hs.2]
  have ht' : |t| ≤ 2 * e := ht.trans (by linarith)
  have hend : t + h ∈ Icc t (t + h) := right_mem_Icc.mpr (by linarith)
  let g (s : ℝ) := f s - deriv f t * (s - t)
  have hgd (s : ℝ) (hs : s ∈ Icc t (t + h)) :
      HasDerivWithinAt g (deriv f s - deriv f t) (Icc t (t + h)) s := by
    have hlin := ((hasDerivAt_id' s).sub_const t).const_mul (deriv f t)
    have hhlin : HasDerivAt (fun y : ℝ => deriv f t * (y - t)) (deriv f t) s := by
      simpa only [mul_one] using hlin
    exact ((hdiff s (hdom s hs)).hasDerivAt.sub hhlin).hasDerivWithinAt
  have hgb (s : ℝ) (hs : s ∈ Ico t (t + h)) : ‖deriv f s - deriv f t‖ ≤ L * h := by
    rw [Real.norm_eq_abs]
    exact (hLip t s ht' (hdom s (Ico_subset_Icc_self hs))).trans
      (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]) hL)
  have hrem := norm_image_sub_le_of_norm_deriv_le_segment' hgd hgb _ hend
  have hrem' : |f (t + h) - f t - deriv f t * h| ≤ L * h * h := by
    simpa only [g, Real.norm_eq_abs, add_sub_cancel_left, sub_self, mul_zero, sub_zero,
      sub_right_comm] using hrem
  have hbound (s a : ℝ) (hs : |s| ≤ 2 * e) (ha : |s| ≤ a) :
      |f s| ≤ C * a ^ 2 * τ ^ 2 :=
    (hc s hs).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ha 2) hC) (sq_nonneg _))
  have hmul : |deriv f t| * h ≤ C * (2 * e) ^ 2 * τ ^ 2 + C * e ^ 2 * τ ^ 2 + L * h * h := by
    calc
      _ = |deriv f t * h| := by rw [abs_mul, abs_of_pos hh]
      _ = |f (t + h) - f t + -(f (t + h) - f t - deriv f t * h)| := by ring_nf
      _ ≤ |f (t + h) - f t| + |f (t + h) - f t - deriv f t * h| := by
        simpa only [abs_neg] using abs_add_le (f (t + h) - f t) (-(f (t + h) - f t - deriv f t * h))
      _ ≤ _ := add_le_add ((abs_sub _ _).trans (add_le_add
        (hbound _ _ (hdom _ hend) (hdom _ hend)) (hbound _ _ ht' ht))) hrem'
  apply (mul_le_mul_iff_of_pos_right hh).mp
  exact hmul.trans_eq (by dsimp [h]; ring)

end TiltedIsing.Impl.RG
