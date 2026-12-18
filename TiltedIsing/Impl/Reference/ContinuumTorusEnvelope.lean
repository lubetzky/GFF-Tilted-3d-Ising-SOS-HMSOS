-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ContinuumTorusLine
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplingDecay
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import Mathlib.Tactic

/-! # A common spatial envelope on the central cell -/

public section

open scoped ENNReal ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem exp_sqrt_le_latticeWeight {d : ℝ} (hd : 0 < d) (x : ℝ × ℝ) :
    Real.exp (-d * √‖x‖) ≤
      (16 * (1 + 40320 / d ^ 8)) * (latticeWeight x.1 * latticeWeight x.2) := by
  let u := ‖x‖
  have hu : 0 ≤ u := norm_nonneg _
  have h₁ : |x.1| ≤ u := norm_fst_le x
  have h₂ : |x.2| ≤ u := norm_snd_le x
  have hc : 0 ≤ 40320 / d ^ 8 := by positivity
  have hprod : (1 + |x.1|) ^ 2 * (1 + |x.2|) ^ 2 ≤ (1 + u) ^ 4 := by
    calc
      _ ≤ (1 + u) ^ 2 * (1 + u) ^ 2 := by gcongr
      _ = _ := by ring
  unfold latticeWeight
  rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg _)).trans ?_
  by_cases h : u ≤ 1
  · calc
      _ ≤ 1 * (2 : ℝ) ^ 4 := by
        refine mul_le_mul (Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg u]))
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) zero_le_one
      _ ≤ _ := by linarith
  · have hp : u ^ 4 * Real.exp (-d * √u) ≤ 40320 / d ^ 8 := by
      have he := Real.pow_div_factorial_le_exp (x := d * √u) (by positivity) 8
      norm_num at he
      have hs : (√u) ^ 8 = u ^ 4 := by
        rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt hu]
      rw [mul_pow, hs] at he
      have ht : d ^ 8 * u ^ 4 ≤ Real.exp (d * √u) * 40320 :=
        (div_le_iff₀ (by norm_num)).mp he
      rw [neg_mul, Real.exp_neg, le_div_iff₀ (by positivity)]
      calc
        u ^ 4 * (Real.exp (d * √u))⁻¹ * d ^ 8
            = (d ^ 8 * u ^ 4) * (Real.exp (d * √u))⁻¹ := by ring
        _ ≤ (Real.exp (d * √u) * 40320) * (Real.exp (d * √u))⁻¹ :=
          mul_le_mul_of_nonneg_right ht (by positivity)
        _ = 40320 := by field_simp
    calc
      _ ≤ Real.exp (-d * √u) * (2 * u) ^ 4 := by gcongr; linarith
      _ = 16 * (u ^ 4 * Real.exp (-d * √u)) := by ring
      _ ≤ _ := by linarith

private theorem norm_le_norm_sub_image {L : ℝ} (hL : 0 < L)
    {x : ℝ × ℝ} (hx : ‖x‖ ≤ L / 2) (n : ℤ × ℤ) :
    ‖x‖ ≤ ‖x - (L * (n.1 : ℝ), L * (n.2 : ℝ))‖ := by
  by_cases h : n = 0
  · subst n
    simp only [Prod.fst_zero, Prod.snd_zero, Int.cast_zero, mul_zero]
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, sub_zero]
  have hcoord (t : ℝ) (ht : |t| ≤ L / 2) (k : ℤ) (hk : k ≠ 0) :
      L / 2 ≤ |t - L * k| := by
    have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have hm := mul_le_mul_of_nonneg_left hk' hL.le
    have htri := abs_sub t (t - L * k)
    rw [sub_sub_cancel, abs_mul, abs_of_pos hL] at htri
    linarith
  refine hx.trans ?_
  by_cases h₁ : n.1 = 0
  · have h₂ : n.2 ≠ 0 := fun hh => h (Prod.ext h₁ hh)
    refine (hcoord x.2 ((norm_snd_le x).trans hx) n.2 h₂).trans ?_
    simpa only [Real.norm_eq_abs, Prod.snd_sub] using
      norm_snd_le (x - (L * (n.1 : ℝ), L * (n.2 : ℝ)))
  · refine (hcoord x.1 ((norm_fst_le x).trans hx) n.1 h₁).trans ?_
    simpa only [Real.norm_eq_abs, Prod.fst_sub] using
      norm_fst_le (x - (L * (n.1 : ℝ), L * (n.2 : ℝ)))

/-- Periodizing a smooth inverse Fourier kernel with a stretched exponential
bound spends half the exponent to sum the signed images. The remaining
half bounds the sampled line on its central cell. -/
theorem torusProbeKernel_central_decay_of_planar {c s L A a : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hA : 0 ≤ A) (ha : 0 < a)
    (m : ℝ × ℝ → ℂ) (hm : ContDiff ℝ ∞ m)
    (hzero : ∀ q, c ≤ planeNorm q → m q = 0)
    (hdecay : ∀ y, ‖shellInverseFourierInterpolation m y‖ ≤
      A * Real.exp (-a * √(s * ‖y‖)))
    {x : ℝ × ℝ} (hL : 1 ≤ s*L) (hx : ‖x‖ ≤ L/2) :
    ‖torusProbeKernel c L m x‖ ≤
      A * (16 * (1 + 40320 / (a/2)^8)) * 17^2 * Real.exp (-(a/2) * √(s * ‖x‖)) := by
  let d := a / 2
  let C := 16 * (1 + 40320 / d ^ 8)
  have hd : 0 < d := by dsimp [d]; positivity
  have hC : 0 < C := by unfold C; positivity
  have hL₀ : 0 < L := pos_of_mul_pos_right ((by norm_num : (0 : ℝ) < 1).trans_le hL) hs.le
  let T := s * L
  let y := s • x
  let G := shellInverseFourierInterpolation m
  let f (n : ℤ × ℤ) := imageSign n * G (x - (L * (n.1 : ℝ), L * (n.2 : ℝ)))
  let l₁ (n : ℤ) := latticeWeight (y.1 - T * n)
  let l₂ (n : ℤ) := latticeWeight (y.2 - T * n)
  let M := A * Real.exp (-d * √(s * ‖x‖)) * C
  have hℓ₁ : Summable l₁ := summable_imageRow_terms (by dsimp [T]; positivity) _
  have hℓ₂ : Summable l₂ := summable_imageRow_terms (by dsimp [T]; positivity) _
  have hsum : Summable (fun n : ℤ × ℤ => l₁ n.1 * l₂ n.2) :=
    hℓ₁.mul_of_nonneg hℓ₂ (fun _ => latticeWeight_nonneg _) (fun _ => latticeWeight_nonneg _)
  have hdom (n : ℤ × ℤ) : ‖f n‖ ≤ M * (l₁ n.1 * l₂ n.2) := by
    let u := x - (L * (n.1 : ℝ), L * (n.2 : ℝ))
    have hu := norm_le_norm_sub_image hL₀ hx n
    have he : Real.exp (-d * √(s * ‖u‖)) ≤ Real.exp (-d * √(s * ‖x‖)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu hs.le))
        (by linarith)
    have hl := exp_sqrt_le_latticeWeight hd (s • u)
    have hrescale : s • u = (y.1 - T * (n.1 : ℝ), y.2 - T * (n.2 : ℝ)) := by
      apply Prod.ext <;> simp [u, y, T, smul_eq_mul] <;> ring
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, hrescale] at hl
    change Real.exp (-d * √(s * ‖u‖)) ≤ C * (l₁ n.1 * l₂ n.2) at hl
    dsimp only [f]
    rw [norm_mul, norm_imageSign, one_mul]
    refine (hdecay u).trans ?_
    rw [show -a * √(s * ‖u‖) = -d * √(s * ‖u‖) + -d * √(s * ‖u‖) by
      dsimp [d]; ring, Real.exp_add]
    calc
      _ ≤ A * (Real.exp (-d * √(s * ‖x‖)) * (C * (l₁ n.1 * l₂ n.2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he hl (by positivity) (by positivity)) (by positivity)
      _ = _ := by unfold M; ring
  have hrow (t : ℝ) (ht : |t| ≤ T / 2) : imageRow T t ≤ 17 := by
    have hT : 0 < T := by dsimp [T]; positivity
    have hT₂ : 1 ≤ T ^ 2 := one_le_pow₀ hL
    rw [imageRow_eq_add_imageTail hT]
    have he := (imageTail_le hT ht).trans (div_le_self (by norm_num) hT₂)
    linarith [latticeWeight_le_one t]
  have hy₁ : |y.1| ≤ T / 2 := by
    have hn := (norm_fst_le y).trans (show ‖y‖ ≤ T / 2 by
      rw [show ‖y‖ = s * ‖x‖ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]]
      simpa only [T, ← mul_div_assoc] using mul_le_mul_of_nonneg_left hx hs.le)
    exact hn
  have hy₂ : |y.2| ≤ T / 2 := by
    have hn := (norm_snd_le y).trans (show ‖y‖ ≤ T / 2 by
      rw [show ‖y‖ = s * ‖x‖ by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]]
      simpa only [T, ← mul_div_assoc] using mul_le_mul_of_nonneg_left hx hs.le)
    exact hn
  have hsumM := hsum.mul_left M
  have hf := hsumM.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  rw [torusProbeKernel, irModeSum_eq_image hc m hm hzero hL₀]
  change ‖∑' n, f n‖ ≤ _
  calc
    ‖∑' n, f n‖ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hf
    _ ≤ ∑' n : ℤ × ℤ, M * (l₁ n.1 * l₂ n.2) := hf.tsum_le_tsum hdom hsumM
    _ = M * (imageRow T y.1 * imageRow T y.2) := by
      rw [tsum_mul_left, ← hℓ₁.tsum_mul_tsum hℓ₂ hsum]
      rfl
    _ ≤ M * (17 * 17) := mul_le_mul_of_nonneg_left (mul_le_mul (hrow _ hy₁) (hrow _ hy₂)
      (tsum_nonneg (fun _ => latticeWeight_nonneg _)) (by norm_num)) (by dsimp [M]; positivity)
    _ = _ := by unfold M; ring

/-- One stretched-exponential envelope dominates every absorbed torus line
on the central cell once the period is at least one receiving length
(the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem absorbedTorusShell_central_decay (P : GMT20Parameters) {c : ℝ} (hc : 0 < c) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ (j : ℕ) (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ (w : ℤˣ) (L : ℝ) (x : ℝ × ℝ),
        let s := ((2 : ℝ) ^ j)⁻¹
        1 ≤ s * L → ‖x‖ ≤ L / 2 →
        ‖P.positionPropagator c L j z w x‖ ≤ A * s * Real.exp (-a * √(s * ‖x‖)) := by
  obtain ⟨A, a, hA, ha, hdecay⟩ := absorbedPlanarShell_decay P hc
  let C := 16 * (1 + 40320 / (a/2)^8)
  refine ⟨A * C * 17^2, a/2, by positivity, by positivity, ?_⟩
  intro j z hz w L x s hL hx
  have hs : 0 < s := by dsimp [s]; positivity
  let m := P.shellMultiplier c j z w
  have hm := P.contDiff_shellMultiplier c hc j (hz.trans_lt (by norm_num)) w
  have hzero : ∀ q, c ≤ planeNorm q → m q = 0 := fun q hq =>
    P.shellMultiplier_eq_zero_of_le c hc j z w hq
  change ‖torusProbeKernel c L m x‖ ≤ _
  refine (torusProbeKernel_central_decay_of_planar hc hs (mul_nonneg hA.le hs.le)
    ha m hm hzero (hdecay j z hz w) hL hx).trans_eq ?_
  unfold C
  ring

end TiltedIsing.Impl.Reference.Packet7R1
