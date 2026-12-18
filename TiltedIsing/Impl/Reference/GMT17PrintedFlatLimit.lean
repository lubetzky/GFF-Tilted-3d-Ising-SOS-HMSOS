-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedMeasuredLimit
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2TerminalVariation
import Mathlib.Tactic

/-! # Passing from a measured history to its flat limit -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG Metric Filter
open scoped Topology

private theorem prefixBeta_sub_le_of_geometric_history {j : ℕ}
    (f : (Fin (j + 1) → ℂ) → ℂ) {e A θ b M : ℝ}
    (he : 0 < e) (hA : 0 ≤ A) (hθ : 0 ≤ θ) (hb : 0 < b) (hθb : θ < b) (hM : 0 ≤ M)
    (hana : AnalyticOnNhd ℂ f (ball 0 (4 * e)))
    (hmark : ∀ v, ‖v‖ ≤ 3 * e → ∀ k : Fin (j + 1),
      ‖fderiv ℂ f v (Pi.single k 1)‖ ≤ A * θ ^ (j - k.val) * e)
    {u v : Fin (j + 1) → ℂ} (hu : ‖u‖ ≤ e) (hv : ‖v‖ ≤ e)
    (hclose : ∀ k, ‖u k - v k‖ ≤ M * b ^ k.val) :
    ‖f u - f v‖ ≤ (A * e * M * (1 - θ / b)⁻¹) * b ^ j := by
  let w (x : ℝ) := v + x • (u - v)
  have hw (x : ℝ) : w x = (1 - x) • v + x • u := by
    simp only [w, smul_sub, sub_smul, one_smul]
    abel
  have hwNorm {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : ‖w x‖ ≤ e := by
    rw [hw]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hx.2), abs_of_nonneg hx.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hx.2))
      (mul_le_mul_of_nonneg_left hu hx.1)).trans_eq (by ring)
  have hder {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => f (w s)) (fderiv ℂ f (w x) (u - v)) x := by
    have hl : HasDerivAt w (u - v) x := by
      simpa only [w, one_smul] using ((hasDerivAt_id' x).smul_const (u - v)).const_add v
    have hf := (hana (w x) (mem_ball_zero_iff.mpr ((hwNorm hx).trans_lt (by linarith)))).differentiableAt
    exact (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hl
  have hnorm {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ‖fderiv ℂ f (w x) (u - v)‖ ≤ (A * e * M * (1 - θ / b)⁻¹) * b ^ j := by
    rw [terminalVariation_linear_apply]
    have hk (k : Fin (j + 1)) :
        ‖(u - v) k * fderiv ℂ f (w x) (Pi.single k 1)‖ ≤
          M * b ^ k.val * (A * θ ^ (j - k.val) * e) := by
      rw [norm_mul]
      exact mul_le_mul (hclose k) (hmark (w x) ((hwNorm hx).trans (by linarith)) k)
        (norm_nonneg _) (by positivity)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hk k).trans ?_)
    next =>
      have heq : (∑ k : Fin (j + 1), M * b ^ k.val * (A * θ ^ (j - k.val) * e)) =
          (A * e * M) * (∑ k : Fin (j + 1), θ ^ (j - k.val) * b ^ k.val) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [heq, Fin.sum_univ_eq_sum_range (fun k => θ ^ (j - k) * b ^ k)]
      exact (mul_le_mul_of_nonneg_left (criticalBeta_memory_sum_le hθ hb hθb j)
        (by positivity)).trans_eq (by ring)
  have H := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun x hx => (hder hx).hasDerivWithinAt) (fun x hx => hnorm ⟨hx.1, hx.2.le⟩)
  have hw0 : w 0 = v := by simp [w]
  have hw1 : w 1 = u := by simp [hw]
  simpa only [hw0, hw1] using H

private theorem flatTaylorBetaV2_tendsto_of_marks (D : AdaptedInfraredCutoffData)
    {e A θ : ℝ} (he : 0 < e) (hA : 0 ≤ A) (hθ : 0 ≤ θ) (hθ₁ : θ < 1)
    (hAna : ∀ j, AnalyticOnNhd ℂ (coefficientRgComplexReferencePrefixBeta D j) (ball 0 (4 * e)))
    (hMark : ∀ j (v : Fin (j + 1) → ℂ), ‖v‖ ≤ 3 * e → ∀ k : Fin (j + 1),
      ‖fderiv ℂ (coefficientRgComplexReferencePrefixBeta D j) v (Pi.single k 1)‖ ≤
        A * θ ^ (j - k.val) * e)
    (hReal : ∀ (l : ℕ → ℝ), (∀ k, |l k| ≤ e) → ∀ j,
      normalizedPureReferenceBeta D l j =
        (coefficientRgComplexReferencePrefixBeta D j (fun k => (l k.val : ℂ))).re)
    (l : ℕ → ℝ) (t K b : ℝ) (hK : 0 ≤ K) (hb : 0 < b) (hb₁ : b < 1)
    (hl : ∀ k, |l k| ≤ e) (ht : |t| ≤ e) (hclose : ∀ k, |l k - t| ≤ K * b ^ k)
    (hMeasured : Tendsto (normalizedPureReferenceBeta D l) atTop (𝓝 0)) :
    Tendsto (normalizedPureReferenceBeta D (fun _ => t)) atTop (𝓝 0) := by
  let B := max b ((θ + 1) / 2)
  have hB : 0 < B := hb.trans_le (le_max_left _ _)
  have hB₁ : B < 1 := max_lt hb₁ (by linarith)
  have hθB : θ < B := (show θ < (θ + 1) / 2 by linarith).trans_le (le_max_right _ _)
  let C := A * e * K * (1 - θ / B)⁻¹
  have hApprox (j : ℕ) :
      |normalizedPureReferenceBeta D l j - normalizedPureReferenceBeta D (fun _ => t) j| ≤ C * B ^ j := by
    let u : Fin (j + 1) → ℂ := fun k => l k.val
    let v : Fin (j + 1) → ℂ := fun _ => t
    have hu : ‖u‖ ≤ e := (pi_norm_le_iff_of_nonneg he.le).mpr fun k => by
      simpa only [u, Complex.norm_real, Real.norm_eq_abs] using hl k
    have hv : ‖v‖ ≤ e := (pi_norm_le_iff_of_nonneg he.le).mpr fun _ => by
      simpa only [v, Complex.norm_real, Real.norm_eq_abs] using ht
    rw [hReal l hl j, hReal (fun _ => t) (fun _ => ht) j, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans
      (prefixBeta_sub_le_of_geometric_history _ he hA hθ hB hθB hK
        (hAna j) (hMark j) hu hv fun k => ?_)
    rw [show u k - v k = ((l k.val - t : ℝ) : ℂ) from (Complex.ofReal_sub _ _).symm,
      Complex.norm_real, Real.norm_eq_abs]
    exact (hclose k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le (le_max_left _ _) _) hK)
  have hGeom : Tendsto (fun j : ℕ => C * B ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hB.le hB₁).const_mul C
  have hSub : Tendsto (fun j => normalizedPureReferenceBeta D l j -
      normalizedPureReferenceBeta D (fun _ => t) j) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGeom
      (fun _ => abs_nonneg _) hApprox
  simpa only [sub_sub_cancel, sub_zero] using hMeasured.sub hSub

/-- At a fixed adapted chart, an exponentially convergent history and
the flat history at its limit have the same asymptotic reference beta.
The radius precedes the history, its limit, and the terminal shell.
The exponent of the measured history may be smaller than one half.
This passes from the measured comparison toward the flat limit in
Lemma 5.23 [`lem:reference-localization-comparison`]. -/
theorem printedFlatTaylorBetaV2_tendsto_of_measuredBeta (D : AdaptedInfraredCutoffData) :
    ∃ e : ℝ, 0 < e ∧ ∀ (l : ℕ → ℝ) (t K b : ℝ), 0 ≤ K → 0 < b → b < 1 →
      (∀ k, |l k| ≤ e) → |t| ≤ e → (∀ k, |l k - t| ≤ K * b ^ k) →
      Tendsto (normalizedPureReferenceBeta D l) atTop (𝓝 0) →
      Tendsto (normalizedPureReferenceBeta D (fun _ => t)) atTop (𝓝 0) := by
  obtain ⟨e, A, θ, he, hA, hθ, hθr, hMarks⟩ :=
    normalizedPureReferenceBeta_complexRestrictionAndMarks D
  obtain ⟨hAna, hMark, hReal⟩ := hMarks e he le_rfl
  exact ⟨e, he, flatTaylorBetaV2_tendsto_of_marks D he hA.le hθ.le
    (hθr.trans criticalTailRatio_lt_one) hAna hMark hReal⟩

end TiltedIsing.Impl.Reference.GMT17Printed
