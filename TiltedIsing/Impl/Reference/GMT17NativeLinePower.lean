-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeLineMajorant
import all TiltedIsing.Impl.Reference.GMT17NativeLineMajorant
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-! # Fixed-scale polynomial moments of the native line

One extra spatial moment on the full set of vertices is available
after spending the first moment on the sine readout.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT20Parameters TiltedIsing.Impl.RG

/-- Every fixed spatial moment of the plane line has a summable envelope
uniform in the incoming ratio on a compact subdisc. -/
theorem planeCovariance_powerMoment_majorant (j p : ℕ) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ M : Position → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (a b : Fin 4) (x : Position),
        (1 + ‖realPosition x‖) ^ p * ‖planeCovariance j z (0, a) (-x, b)‖ ≤ M x := by
  classical
  choose C hC hdec using fun a : Fin 4 =>
    covarianceLift_interpolation_decay_uniform j a (p + 4) hρ₀ hρ₁
  let D := ∑ a : Fin 4, C a
  let w (k : ℤ) := latticeWeight (k : ℝ)
  let W (x : Position) := w x.1 * w x.2
  have hw : Summable w := by
    simpa [w] using summable_latticeWeight_sub 0 (h := 1) zero_lt_one
  have hW : Summable W := hw.mul_of_nonneg hw (fun _ => latticeWeight_nonneg _)
    (fun _ => latticeWeight_nonneg _)
  have hW₀ (x : Position) : 0 ≤ W x :=
    mul_nonneg (latticeWeight_nonneg _) (latticeWeight_nonneg _)
  have hD : 0 ≤ D := Finset.sum_nonneg fun a _ => hC a
  refine ⟨fun x => D * W x, hW.mul_left D, fun x => mul_nonneg hD (hW₀ x), ?_⟩
  intro z hz a b x
  by_cases hab : a = b
  · have h := hdec a z hz (-realPosition x)
    rw [planeCovariance_eq_interpolation j z (0, a) (-x, b) hab]
    simp only [zero_sub, neg_neg, norm_neg] at h ⊢
    have hWq : W x = ((1 + |(x.1 : ℝ)|) ^ 2 * (1 + |(x.2 : ℝ)|) ^ 2)⁻¹ := by
      simp [W, w, latticeWeight, mul_comm]
    rw [hWq, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    have h₁ : |(x.1 : ℝ)| ≤ ‖realPosition x‖ := by
      simp [Prod.norm_def, Real.norm_eq_abs, realPosition]
    have h₂ : |(x.2 : ℝ)| ≤ ‖realPosition x‖ := by
      simp [Prod.norm_def, Real.norm_eq_abs, realPosition]
    have hp : (1 + |(x.1 : ℝ)|) ^ 2 * (1 + |(x.2 : ℝ)|) ^ 2 ≤ (1 + ‖realPosition x‖) ^ 4 := by
      rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
      gcongr
    calc
      _ ≤ (1 + ‖realPosition x‖) ^ p *
          ‖shellInverseFourierInterpolation (covarianceLift j z a) (-realPosition x)‖ *
          (1 + ‖realPosition x‖) ^ 4 := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by rw [pow_add]; ring
      _ ≤ D := h.trans (Finset.single_le_sum (fun a _ => hC a) (Finset.mem_univ a))
  · simp only [planeCovariance, ite_eq_right hab, norm_zero, mul_zero]
    exact mul_nonneg hD (hW₀ x)

/-- Every fixed spatial moment of the centered torus line and plane line
shares a summable period-independent envelope on the same ratio disc. -/
theorem covariance_powerMoment_common_majorant (j p : ℕ) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∃ M : Position → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (a b : Fin 4) (x : Position),
        (1 + ‖realPosition x‖) ^ p * ‖planeCovariance j z (0, a) (-x, b)‖ ≤ M x ∧
        ∀ n : ℕ, x ∈ relativePositions n →
          (1 + ‖realPosition x‖) ^ p * ‖finiteCovariance n j z (0, a) (-x, b)‖ ≤ M x := by
  obtain ⟨P, hP, hP₀, hPbound⟩ := planeCovariance_powerMoment_majorant j p hρ₀ hρ₁
  obtain ⟨C, hC, hwrap⟩ := norm_finiteCovariance_sub_plane_le j (p + 4) hρ₀ hρ₁
  let E (x : Position) := C * ((1 + ‖realPosition x‖) ^ 4)⁻¹
  have hE (x : Position) : 0 ≤ E x := mul_nonneg hC (by positivity)
  refine ⟨fun x => P x + E x, hP.add (summable_inverse_fourth.mul_left C),
    fun x => add_nonneg (hP₀ x) (hE x), ?_⟩
  intro z hz a b x
  refine ⟨(hPbound z hz a b x).trans (le_add_of_nonneg_right (hE x)), ?_⟩
  intro n hx
  have hx' : ‖realPosition x‖ ≤ (side n : ℝ) / 2 := relativePositions_norm_le n hx
  let G := finiteCovariance n j z (0, a) (-x, b)
  let g := planeCovariance j z (0, a) (-x, b)
  have herr : ‖G - g‖ ≤ C / (1 + ‖realPosition x‖) ^ (p + 4) := by
    refine (hwrap n z hz (0, a) (-x, b) (by simpa using hx')).trans ?_
    apply div_le_div_of_nonneg_left hC (by positivity)
    exact pow_le_pow_left₀ (by positivity) (add_le_add_right hx' 1) _
  have herr' : (1 + ‖realPosition x‖) ^ p * ‖G - g‖ ≤ E x := by
    refine (mul_le_mul_of_nonneg_left herr (by positivity)).trans_eq ?_
    dsimp only [E]
    have hpos : 0 < 1 + ‖realPosition x‖ := by positivity
    rw [pow_add]
    field_simp [hpos.ne']
  have hnorm : ‖G‖ ≤ ‖g‖ + ‖G - g‖ := by
    calc
      ‖G‖ = ‖g + (G - g)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  calc
    _ ≤ (1 + ‖realPosition x‖) ^ p * (‖g‖ + ‖G - g‖) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hPbound z hz a b x) herr'

end TiltedIsing.Impl.Reference.GMT17Native
