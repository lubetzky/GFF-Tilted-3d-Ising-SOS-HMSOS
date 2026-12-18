-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneImages
public import TiltedIsing.Impl.Reference.GMT17NativePlaneUniform
import TiltedIsing.Impl.Reference.GMT17PureLocalImageComparison
import Mathlib.Tactic

/-! # Uniform comparison of the dressed shell and its plane limit

On the centered square, every nonzero antiperiodic image in (6.43)
must travel at least half the period. Arbitrary polynomial decay then
controls the wrapping images, uniformly on each compact ratio disc. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG

private theorem halfPeriod_mul_abs_le {L x : ℝ} (hL : 0 ≤ L) (hx : |x| ≤ L / 2)
    (k : ℤ) : L / 2 * |(k : ℝ)| ≤ |x - L * k| := by
  by_cases hk : k = 0
  · simp [hk]
  have hk₁ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have he : L * (k : ℝ) = x - (x - L * k) := by ring
  have hab := abs_add_le x (-(x - L * k))
  rw [← sub_eq_add_neg, ← he, abs_mul, abs_of_nonneg hL, abs_neg] at hab
  have hm := mul_le_mul_of_nonneg_left hk₁ hL
  linarith

private theorem image_argument_lower {L : ℝ} (hL : 0 ≤ L) {x : ℝ × ℝ}
    (hx₁ : |x.1| ≤ L / 2) (hx₂ : |x.2| ≤ L / 2) {k : Position} (hk : k ≠ 0) :
    L / 2 ≤ ‖x - (L * (k.1 : ℝ), L * (k.2 : ℝ))‖ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hL' : 0 ≤ L / 2 := by positivity
  by_cases h : k.1 = 0
  · have h' : k.2 ≠ 0 := fun h' => hk (Prod.ext h h')
    have hk₂ : (1 : ℝ) ≤ |(k.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h'
    exact (le_mul_of_one_le_right hL' hk₂).trans
      ((halfPeriod_mul_abs_le hL hx₂ k.2).trans (le_max_right _ _))
  · have hk₁ : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h
    exact (le_mul_of_one_le_right hL' hk₁).trans
      ((halfPeriod_mul_abs_le hL hx₁ k.1).trans (le_max_left _ _))

private theorem image_weight_le {L : ℝ} (hL : 2 ≤ L) {x : ℝ × ℝ}
    (hx₁ : |x.1| ≤ L / 2) (hx₂ : |x.2| ≤ L / 2) (k : Position) :
    (1 + |(k.1 : ℝ)|) ^ 2 * (1 + |(k.2 : ℝ)|) ^ 2 ≤
      (1 + ‖x - (L * (k.1 : ℝ), L * (k.2 : ℝ))‖) ^ 4 := by
  have hL' : 1 ≤ L / 2 := by linarith
  have h₁ := (le_mul_of_one_le_left (abs_nonneg (k.1 : ℝ)) hL').trans
    (halfPeriod_mul_abs_le (by linarith) hx₁ k.1)
  have h₂ := (le_mul_of_one_le_left (abs_nonneg (k.2 : ℝ)) hL').trans
    (halfPeriod_mul_abs_le (by linarith) hx₂ k.2)
  let y := x - (L * (k.1 : ℝ), L * (k.2 : ℝ))
  have hy₁ : |(k.1 : ℝ)| ≤ ‖y‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact h₁.trans (le_max_left _ _)
  have hy₂ : |(k.2 : ℝ)| ≤ ‖y‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact h₂.trans (le_max_right _ _)
  calc
    _ ≤ (1 + ‖y‖) ^ 2 * (1 + ‖y‖) ^ 2 := by gcongr
    _ = _ := by rw [← pow_add]

private theorem image_series_sub_le {G : (ℝ × ℝ) → ℂ} {C L : ℝ} (hC : 0 ≤ C)
    (hL : 2 ≤ L) (d : ℕ) (hG : ∀ y, ‖G y‖ * (1 + ‖y‖) ^ (d + 4) ≤ C)
    (x : ℝ × ℝ) (hx₁ : |x.1| ≤ L / 2) (hx₂ : |x.2| ≤ L / 2) :
    ‖(∑' k : Position, imageSign k * G (x - (L * (k.1 : ℝ), L * (k.2 : ℝ)))) - G x‖ ≤
      (C * (∑' k : ℤ, latticeWeight (k : ℝ)) ^ 2) / (1 + L / 2) ^ d := by
  let w (k : ℤ) := latticeWeight (k : ℝ)
  let y (k : Position) := x - (L * (k.1 : ℝ), L * (k.2 : ℝ))
  let f (k : Position) := imageSign k * G (y k)
  let W (k : Position) := w k.1 * w k.2
  have hw : Summable w := by simpa [w] using summable_latticeWeight_sub 0 (h := 1) zero_lt_one
  have hW : Summable W := hw.mul_of_nonneg hw (fun _ => latticeWeight_nonneg _)
    (fun _ => latticeWeight_nonneg _)
  have hW₀ (k : Position) : 0 ≤ W k :=
    mul_nonneg (latticeWeight_nonneg _) (latticeWeight_nonneg _)
  have hWq (k : Position) :
      W k = ((1 + |(k.1 : ℝ)|) ^ 2 * (1 + |(k.2 : ℝ)|) ^ 2)⁻¹ := by
    simp [W, w, latticeWeight, mul_comm]
  have hdom (k : Position) : ‖f k‖ ≤ C * W k := by
    rw [show ‖f k‖ = ‖G (y k)‖ from by simp [f, norm_imageSign], hWq, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    simp only [pow_add] at hG
    calc
      _ ≤ ‖G (y k)‖ * (1 + ‖y k‖) ^ 4 :=
        mul_le_mul_of_nonneg_left (image_weight_le hL hx₁ hx₂ k) (norm_nonneg _)
      _ ≤ ‖G (y k)‖ * ((1 + ‖y k‖) ^ d * (1 + ‖y k‖) ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact le_mul_of_one_le_left (by positivity)
          (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg (y k))))
      _ ≤ C := hG _
  have hf : Summable f := ((hW.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) hdom).of_norm
  have hy₀ : y 0 = x := by
    apply Prod.ext <;> simp [y]
  have hf₀ : f 0 = G x := by simp [f, hy₀, imageSign]
  change ‖(∑' k, f k) - G x‖ ≤ _
  rw [hf.tsum_eq_add_tsum_ite 0, hf₀, add_sub_cancel_left]
  let g (k : Position) := if k = 0 then 0 else f k
  set R := (1 + L / 2) ^ d with hRdef
  have hR : 0 < R := by positivity
  have hdom' (k : Position) : ‖g k‖ ≤ (C / R) * W k := by
    by_cases hk : k = 0
    · simpa [g, hk] using mul_nonneg (div_nonneg hC hR.le) (hW₀ k)
    dsimp only [g]
    rw [ite_eq_right hk, show ‖f k‖ = ‖G (y k)‖ from by simp [f, norm_imageSign],
      hWq, ← div_eq_mul_inv, div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    have hlo : L / 2 ≤ ‖y k‖ := image_argument_lower (by linarith) hx₁ hx₂ hk
    have hRd : R ≤ (1 + ‖y k‖) ^ d :=
      pow_le_pow_left₀ (by linarith) (by linarith) d
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul hRd (image_weight_le hL hx₁ hx₂ k) (by positivity) (by positivity))
      (norm_nonneg _)).trans ?_
    rw [← pow_add]
    exact hG _
  have hsum := hW.mul_left (C / R)
  have hg := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hdom'
  calc
    ‖∑' k, g k‖ ≤ ∑' k, ‖g k‖ := norm_tsum_le_tsum_norm hg
    _ ≤ ∑' k, (C / R) * W k := hg.tsum_le_tsum hdom' hsum
    _ = _ := by
      rw [tsum_mul_left, ← hw.tsum_mul_tsum hw hW]
      ring

/-- The signed wrapping contribution to (6.43) is uniformly of every
inverse polynomial order in the side, for centered lattice separations. -/
theorem norm_finiteCovariance_sub_plane_le (j d : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z : ℂ), ‖z‖ ≤ r → ∀ a b : Leg,
      ‖realPosition (a.1 - b.1)‖ ≤ (side n : ℝ) / 2 →
      ‖finiteCovariance n j z a b - planeCovariance j z a b‖ ≤
        C / (1 + (side n : ℝ) / 2) ^ d := by
  classical
  choose B hB₀ hB using fun γ : Fin 4 =>
    covarianceLift_interpolation_decay_uniform j γ (d + 4) hr₀ hr₁
  let C := ∑ γ : Fin 4, B γ
  have hC : 0 ≤ C := Finset.sum_nonneg fun γ _ => hB₀ γ
  let S := (∑' k : ℤ, latticeWeight (k : ℝ)) ^ 2
  refine ⟨C * S, mul_nonneg hC (sq_nonneg _), ?_⟩
  intro n z hz a b hx
  have hside : (2 : ℝ) ≤ side n := by unfold side; push_cast; linarith
  by_cases hab : a.2 = b.2
  · let G := shellInverseFourierInterpolation (covarianceLift j z a.2)
    let x := -realPosition (a.1 - b.1)
    have hx' : ‖x‖ ≤ (side n : ℝ) / 2 := by simpa [x] using hx
    have hx₁ : |x.1| ≤ (side n : ℝ) / 2 :=
      (le_max_left |x.1| |x.2|).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using hx')
    have hx₂ : |x.2| ≤ (side n : ℝ) / 2 :=
      (le_max_right |x.1| |x.2|).trans (by simpa [Prod.norm_def, Real.norm_eq_abs] using hx')
    rw [finiteCovariance_eq_planeImages n j (hz.trans_lt hr₁),
      planeCovariance_eq_interpolation j z a b hab]
    have hshift (k : Position) :
        planeCovariance j z (a.1 + (side n : ℤ) • k, a.2) b =
          G (x - ((side n : ℝ) * (k.1 : ℝ), (side n : ℝ) * (k.2 : ℝ))) := by
      rw [planeCovariance_eq_interpolation j z (a.1 + (side n : ℤ) • k, a.2) b hab]
      apply congrArg G
      apply Prod.ext <;> simp [x, realPosition] <;> ring
    simp_rw [hshift]
    refine image_series_sub_le hC hside d (fun y => (hB _ z hz y).trans ?_) x hx₁ hx₂
    exact Finset.single_le_sum (fun γ _ => hB₀ γ) (Finset.mem_univ a.2)
  · simp only [finiteCovariance, planeCovariance, ite_eq_right hab, sub_self, norm_zero]
    positivity

end TiltedIsing.Impl.Reference.GMT17Native
