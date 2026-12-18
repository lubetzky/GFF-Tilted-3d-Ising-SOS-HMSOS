-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLogBound
public import TiltedIsing.Impl.KSW.KSWModelReal

/-! # KSW Lemma 6.3, S3 (model part): `t⁻⁴` bounds for `(log P̃)⁗` along slices

With generic coefficients `kswR a b c x y = 4 (a sin²(x/2) + b sin²(y/2) + 2c cos((x+y)/2) sin(x/2) sin(y/2))`
(the real form of the model symbol, `kswRealForm A = kswR (A 0 0) (A 1 1) (A 0 1)`), the slice
`r ↦ kswR a b c (2πr) (2πs)` is `κ₀ + k₁ sin(2πr + π/2) + k₂ sin(2πr + πs)`, so its derivatives
of order `≥ 1` are explicit and the fourth derivative of its logarithm obeys
`≤ K / t⁴` (`t = max |r| |s| ≤ 3/4`) by `ksw_log_fourth_deriv_quadratic`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open scoped ContDiff

noncomputable section

/-- The real form of the model symbol with generic coefficients. -/
def kswR (a b c x y : ℝ) : ℝ :=
  4 * (a * Real.sin (x / 2) ^ 2 + b * Real.sin (y / 2) ^ 2 +
    2 * c * Real.cos ((x + y) / 2) * Real.sin (x / 2) * Real.sin (y / 2))

theorem kswRealForm_eq_kswR (A : Hessian) (θ φ : ℝ) :
    kswRealForm A θ φ = kswR (A 0 0) (A 1 1) (A 0 1) θ φ := rfl

theorem kswR_swap (a b c x y : ℝ) : kswR a b c x y = kswR b a c y x := by
  unfold kswR
  rw [add_comm y x]
  ring

/-- `p sin(wr + β₁) + q sin(wr + β₂)`. -/
def kswSinSum (w p q β₁ β₂ : ℝ) (r : ℝ) : ℝ :=
  p * Real.sin (w * r + β₁) + q * Real.sin (w * r + β₂)

theorem ksw_deriv_sinSum (w p q β₁ β₂ : ℝ) :
    deriv (kswSinSum w p q β₁ β₂) = kswSinSum w (p * w) (q * w) (β₁ + Real.pi / 2)
      (β₂ + Real.pi / 2) := by
  funext r
  have h1 : HasDerivAt (fun r => Real.sin (w * r + β₁)) (Real.cos (w * r + β₁) * w) r := by
    simpa using (((hasDerivAt_id r).const_mul w).add_const β₁).sin
  have h2 : HasDerivAt (fun r => Real.sin (w * r + β₂)) (Real.cos (w * r + β₂) * w) r := by
    simpa using (((hasDerivAt_id r).const_mul w).add_const β₂).sin
  have := (h1.const_mul p).add (h2.const_mul q)
  have e : kswSinSum w p q β₁ β₂ =
      (fun y => p * Real.sin (w * y + β₁)) + fun y => q * Real.sin (w * y + β₂) := rfl
  rw [e, this.deriv]
  unfold kswSinSum
  rw [show w * r + (β₁ + Real.pi / 2) = (w * r + β₁) + Real.pi / 2 by ring,
    show w * r + (β₂ + Real.pi / 2) = (w * r + β₂) + Real.pi / 2 by ring,
    Real.sin_add_pi_div_two, Real.sin_add_pi_div_two]
  ring

theorem ksw_iteratedDeriv_sinSum (w : ℝ) (j : ℕ) :
    ∀ p q β₁ β₂ : ℝ, iteratedDeriv j (kswSinSum w p q β₁ β₂) =
      kswSinSum w (p * w ^ j) (q * w ^ j) (β₁ + j * (Real.pi / 2)) (β₂ + j * (Real.pi / 2)) := by
  induction j with
  | zero => intro p q β₁ β₂; simp
  | succ j ih =>
    intro p q β₁ β₂
    rw [iteratedDeriv_succ', ksw_deriv_sinSum, ih]
    unfold kswSinSum
    funext r
    push_cast
    ring_nf

theorem ksw_abs_sinSum_le (w p q β₁ β₂ r : ℝ) :
    |kswSinSum w p q β₁ β₂ r| ≤ |p| + |q| := by
  unfold kswSinSum
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := Real.abs_sin_le_one (w * r + β₁)
  have h2 := Real.abs_sin_le_one (w * r + β₂)
  nlinarith [abs_nonneg p, abs_nonneg q]

theorem ksw_contDiff_sinSum (w p q β₁ β₂ : ℝ) : ContDiff ℝ ∞ (kswSinSum w p q β₁ β₂) := by
  unfold kswSinSum
  fun_prop

/-- The slice `r ↦ kswR a b c (2πr) (2πs)` as `κ₀ + sinSum`. -/
theorem ksw_R_slice_eq (a b c s : ℝ) :
    (fun r => kswR a b c (2 * Real.pi * r) (2 * Real.pi * s)) =
      fun r => (2 * a + 4 * b * Real.sin (Real.pi * s) ^ 2 - 4 * c * Real.sin (Real.pi * s) ^ 2) +
        kswSinSum (2 * Real.pi) (-2 * a) (4 * c * Real.sin (Real.pi * s)) (Real.pi / 2)
          (Real.pi * s) r := by
  funext r
  unfold kswR kswSinSum
  have e1 : 2 * Real.pi * r / 2 = Real.pi * r := by ring
  have e2 : 2 * Real.pi * s / 2 = Real.pi * s := by ring
  have e3 : (2 * Real.pi * r + 2 * Real.pi * s) / 2 = Real.pi * r + Real.pi * s := by ring
  rw [e1, e2, e3]
  have e4 : 2 * Real.pi * r + Real.pi / 2 = 2 * (Real.pi * r) + Real.pi / 2 := by ring
  have e5 : 2 * Real.pi * r + Real.pi * s = 2 * (Real.pi * r) + Real.pi * s := by ring
  rw [e4, e5, Real.sin_add_pi_div_two, Real.cos_two_mul, Real.sin_add, Real.sin_two_mul,
    Real.cos_two_mul, Real.cos_add]
  generalize Real.pi * r = A
  generalize Real.pi * s = B
  have hA := Real.sin_sq_add_cos_sq A
  have hA' : Real.cos A ^ 2 = 1 - Real.sin A ^ 2 := by linarith
  rw [hA']
  ring

theorem ksw_R_slice_contDiff (a b c s : ℝ) :
    ContDiff ℝ ∞ (fun r => kswR a b c (2 * Real.pi * r) (2 * Real.pi * s)) := by
  rw [ksw_R_slice_eq]
  exact contDiff_const.add (ksw_contDiff_sinSum _ _ _ _ _)

/-- Higher derivatives (`j ≥ 1`) of the slice: `|g^{(j)}| ≤ 6 B (2π)^j`. -/
theorem ksw_R_slice_iter {a b c B : ℝ} (ha : |a| ≤ B) (hc : |c| ≤ B) (s r : ℝ) (j : ℕ)
    (hj : 1 ≤ j) :
    |iteratedDeriv j (fun r => kswR a b c (2 * Real.pi * r) (2 * Real.pi * s)) r| ≤
      6 * B * (2 * Real.pi) ^ j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [ksw_R_slice_eq, iteratedDeriv_succ']
  have hd : deriv (fun r => (2 * a + 4 * b * Real.sin (Real.pi * s) ^ 2 -
      4 * c * Real.sin (Real.pi * s) ^ 2) +
        kswSinSum (2 * Real.pi) (-2 * a) (4 * c * Real.sin (Real.pi * s)) (Real.pi / 2)
          (Real.pi * s) r) =
      kswSinSum (2 * Real.pi) (-2 * a * (2 * Real.pi)) (4 * c * Real.sin (Real.pi * s) * (2 * Real.pi))
        (Real.pi / 2 + Real.pi / 2) (Real.pi * s + Real.pi / 2) := by
    rw [← ksw_deriv_sinSum]
    funext r
    have h := ((ksw_contDiff_sinSum (2 * Real.pi) (-2 * a)
      (4 * c * Real.sin (Real.pi * s)) (Real.pi / 2) (Real.pi * s)).differentiable
        (by simp)) r
    rw [deriv_const_add]
  rw [hd, ksw_iteratedDeriv_sinSum]
  refine (ksw_abs_sinSum_le _ _ _ _ _ _).trans ?_
  have hpi := Real.pi_pos
  have hp : 0 < (2 * Real.pi) ^ i := by positivity
  have hs := Real.abs_sin_le_one (Real.pi * s)
  have ha2 := abs_le.1 ha
  have hc2 := abs_le.1 hc
  have hx : |-2 * a * (2 * Real.pi)| ≤ 2 * B * (2 * Real.pi) :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hy : |4 * c * Real.sin (Real.pi * s)| ≤ 4 * B := by
    rw [abs_mul, abs_mul]
    have : |(4 : ℝ)| = 4 := by norm_num
    rw [this]
    nlinarith [abs_nonneg c, abs_nonneg (Real.sin (Real.pi * s))]
  have hy' : |4 * c * Real.sin (Real.pi * s) * (2 * Real.pi)| ≤ 4 * B * (2 * Real.pi) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    nlinarith
  have hB : 0 ≤ B := (abs_nonneg a).trans ha
  have e1 : |-2 * a * (2 * Real.pi) * (2 * Real.pi) ^ i| ≤ 2 * B * (2 * Real.pi) ^ (i + 1) := by
    rw [abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 2 * Real.pi), pow_succ]
    nlinarith
  have e2 : |4 * c * Real.sin (Real.pi * s) * (2 * Real.pi) * (2 * Real.pi) ^ i| ≤
      4 * B * (2 * Real.pi) ^ (i + 1) := by
    rw [abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 2 * Real.pi), pow_succ]
    nlinarith
  linarith

/-- First derivative of the slice: `|g'| ≤ 8π² B (|r| + |s|)`. -/
theorem ksw_R_slice_first {a b c B : ℝ} (ha : |a| ≤ B) (hc : |c| ≤ B) (s r : ℝ) :
    |iteratedDeriv 1 (fun r => kswR a b c (2 * Real.pi * r) (2 * Real.pi * s)) r| ≤
      8 * Real.pi ^ 2 * B * (|r| + |s|) := by
  rw [ksw_R_slice_eq, iteratedDeriv_one]
  have hd : deriv (fun r => (2 * a + 4 * b * Real.sin (Real.pi * s) ^ 2 -
      4 * c * Real.sin (Real.pi * s) ^ 2) +
        kswSinSum (2 * Real.pi) (-2 * a) (4 * c * Real.sin (Real.pi * s)) (Real.pi / 2)
          (Real.pi * s) r) =
      kswSinSum (2 * Real.pi) (-2 * a * (2 * Real.pi)) (4 * c * Real.sin (Real.pi * s) * (2 * Real.pi))
        (Real.pi / 2 + Real.pi / 2) (Real.pi * s + Real.pi / 2) := by
    rw [← ksw_deriv_sinSum]
    funext r
    rw [deriv_const_add]
  rw [hd]
  unfold kswSinSum
  have e1 : 2 * Real.pi * r + (Real.pi / 2 + Real.pi / 2) = 2 * Real.pi * r + Real.pi := by ring
  rw [e1, Real.sin_add_pi]
  refine (abs_add_le _ _).trans ?_
  have hpi := Real.pi_pos
  have h1 : |Real.sin (2 * Real.pi * r)| ≤ 2 * Real.pi * |r| := by
    have := Real.abs_sin_le_abs (x := 2 * Real.pi * r)
    rwa [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)] at this
  have h2 : |Real.sin (Real.pi * s)| ≤ Real.pi * |s| := by
    have := Real.abs_sin_le_abs (x := Real.pi * s)
    rwa [abs_mul, abs_of_pos hpi] at this
  have h3 := Real.abs_sin_le_one (2 * Real.pi * r + (Real.pi * s + Real.pi / 2))
  have ha2 := abs_le.1 ha
  have hB : 0 ≤ B := (abs_nonneg a).trans ha
  have hx : |-2 * a * (2 * Real.pi)| ≤ 2 * B * (2 * Real.pi) :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have t1 : |-2 * a * (2 * Real.pi) * -Real.sin (2 * Real.pi * r)| ≤
      2 * B * (2 * Real.pi) * (2 * Real.pi * |r|) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul hx h1 (abs_nonneg _) (by positivity)
  have hy : |4 * c * Real.sin (Real.pi * s) * (2 * Real.pi)| ≤
      4 * B * (Real.pi * |s|) * (2 * Real.pi) := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi), abs_mul, abs_mul]
    have : |(4 : ℝ)| = 4 := by norm_num
    rw [this]
    have := abs_nonneg c
    have := abs_nonneg (Real.sin (Real.pi * s))
    have : 4 * |c| * |Real.sin (Real.pi * s)| ≤ 4 * B * (Real.pi * |s|) :=
      mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
    nlinarith
  have t2 : |4 * c * Real.sin (Real.pi * s) * (2 * Real.pi) *
      Real.sin (2 * Real.pi * r + (Real.pi * s + Real.pi / 2))| ≤
      4 * B * (Real.pi * |s|) * (2 * Real.pi) := by
    rw [abs_mul]
    calc _ ≤ |4 * c * Real.sin (Real.pi * s) * (2 * Real.pi)| * 1 :=
          mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      _ ≤ _ := by linarith
  nlinarith [abs_nonneg r, abs_nonneg s, sq_nonneg Real.pi]

/-- `t⁻⁴` bound for the fourth derivative of `log` of the slice. -/
theorem ksw_R_log4 {a b c B ℓ : ℝ} (ha : |a| ≤ B) (hc : |c| ≤ B) (hℓ : 0 < ℓ) {r s t : ℝ}
    (hr : |r| ≤ t) (hs : |s| ≤ t) (ht : 0 < t) (ht1 : t ≤ 1)
    (hlow : ℓ * t ^ 2 ≤ kswR a b c (2 * Real.pi * r) (2 * Real.pi * s)) :
    |iteratedDeriv 4 (fun r' => Real.log (kswR a b c (2 * Real.pi * r') (2 * Real.pi * s))) r| ≤
      (6 * (6 * B * (2 * Real.pi) ^ 4 / ℓ) ^ 4 + 12 * (6 * B * (2 * Real.pi) ^ 4 / ℓ) ^ 3 +
        7 * (6 * B * (2 * Real.pi) ^ 4 / ℓ) ^ 2 + (6 * B * (2 * Real.pi) ^ 4 / ℓ)) / t ^ 4 := by
  have hB : 0 ≤ B := (abs_nonneg a).trans ha
  have hpi := Real.pi_pos
  have hp3 := Real.pi_gt_three
  set g : ℝ → ℝ := fun r' => kswR a b c (2 * Real.pi * r') (2 * Real.pi * s) with hg
  have hgc : ContDiff ℝ ∞ g := ksw_R_slice_contDiff a b c s
  have hB' : 0 ≤ 6 * B * (2 * Real.pi) ^ 4 := by positivity
  refine ksw_log_fourth_deriv_quadratic hgc (U := {y | 0 < g y})
    (isOpen_lt continuous_const hgc.continuous) (fun y hy => hy) (y := r)
    (lt_of_lt_of_le (by positivity) hlow) hℓ hB' ht ht1 hlow ?_ ?_
  · have h1 := ksw_R_slice_first (b := b) ha hc s r
    refine h1.trans ?_
    have h2 : 8 * Real.pi ^ 2 * B * (|r| + |s|) ≤ 8 * Real.pi ^ 2 * B * (2 * t) := by
      gcongr; linarith
    refine h2.trans ?_
    have hp2 : 1 ≤ Real.pi ^ 2 := by nlinarith
    have : 16 * Real.pi ^ 2 ≤ 6 * (2 * Real.pi) ^ 4 := by
      have : (2 * Real.pi) ^ 4 = 16 * Real.pi ^ 2 * Real.pi ^ 2 := by ring
      rw [this]; nlinarith
    nlinarith [mul_nonneg hB ht.le]
  · intro j hj2 hj4
    refine (ksw_R_slice_iter ha hc s r j (by omega)).trans ?_
    have : (2 * Real.pi) ^ j ≤ (2 * Real.pi) ^ 4 :=
      pow_le_pow_right₀ (by linarith) hj4
    nlinarith [mul_nonneg hB (by positivity : (0:ℝ) ≤ 6)]

/-- `|sin (π x)| ≥ (2/3) |x|` for `|x| ≤ 3/4`. -/
theorem ksw_abs_sin_pi_lower {x : ℝ} (hx : |x| ≤ 3 / 4) : 2 / 3 * |x| ≤ |Real.sin (Real.pi * x)| := by
  have hpi := Real.pi_pos
  wlog hx0 : 0 ≤ x generalizing x
  · have := this (x := -x) (by rwa [abs_neg]) (by linarith [not_le.1 hx0])
    rwa [abs_neg, mul_neg, Real.sin_neg, abs_neg] at this
  rw [abs_of_nonneg hx0] at hx ⊢
  rcases le_or_gt x (1 / 2) with h | h
  · have := Real.mul_abs_le_abs_sin (x := Real.pi * x)
      (by rw [abs_of_nonneg (by positivity)]; nlinarith)
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi * x)] at this
    have e : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    rw [e] at this
    linarith
  · have := Real.mul_abs_le_abs_sin (x := Real.pi * (1 - x))
      (by rw [abs_of_nonneg (by nlinarith)]; nlinarith)
    rw [abs_of_nonneg (by nlinarith : 0 ≤ Real.pi * (1 - x))] at this
    have e : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
    rw [e, show Real.pi * (1 - x) = Real.pi - Real.pi * x by ring, Real.sin_pi_sub] at this
    linarith

theorem ksw_sin_pi_sq_lower {x : ℝ} (hx : |x| ≤ 3 / 4) : 4 / 9 * x ^ 2 ≤ Real.sin (Real.pi * x) ^ 2 := by
  have h := ksw_abs_sin_pi_lower hx
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rw [sq_abs] at h2
  nlinarith [sq_abs x]

/-- Lower bound of the real form on `max |r| |s| ≤ 3/4` (distance to `ℤ²` is the sup norm). -/
theorem ksw_realForm_lower_sup {A : Hessian} (h0 : 0 < A 0 0) (h1 : 0 < A 1 1)
    (hd : 0 ≤ A 0 0 * A 1 1 - A 0 1 ^ 2) {r s t : ℝ}
    (ht : t = max |r| |s|) (ht1 : t ≤ 3 / 4) :
    4 * ((A 0 0 * A 1 1 - A 0 1 ^ 2) / (A 0 0 + A 1 1)) * (4 / 9) * t ^ 2 ≤
      kswRealForm A (2 * Real.pi * r) (2 * Real.pi * s) := by
  have h := ksw_realForm_lower h0 h1 hd (2 * Real.pi * r) (2 * Real.pi * s)
  have e1 : 2 * Real.pi * r / 2 = Real.pi * r := by ring
  have e2 : 2 * Real.pi * s / 2 = Real.pi * s := by ring
  rw [e1, e2] at h
  have hdet : 0 ≤ (A 0 0 * A 1 1 - A 0 1 ^ 2) / (A 0 0 + A 1 1) := by positivity
  have hr' := ksw_sin_pi_sq_lower (x := r) (by rw [ht] at ht1; exact (le_max_left _ _).trans ht1)
  have hs' := ksw_sin_pi_sq_lower (x := s) (by rw [ht] at ht1; exact (le_max_right _ _).trans ht1)
  have hmax : t ^ 2 ≤ r ^ 2 + s ^ 2 := by
    rcases max_choice |r| |s| with h' | h'
    · rw [ht, h', sq_abs]; nlinarith [sq_nonneg s]
    · rw [ht, h', sq_abs]; nlinarith [sq_nonneg r]
  refine le_trans ?_ h
  have : 4 / 9 * t ^ 2 ≤ Real.sin (Real.pi * r) ^ 2 + Real.sin (Real.pi * s) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 4 * ((A 0 0 * A 1 1 - A 0 1 ^ 2) / (A 0 0 + A 1 1)))]

/-- Elementary Taylor estimates for `sin²` and the cross term. -/
theorem ksw_taylor_uv {u v m : ℝ} (hu : |u| ≤ m) (hv : |v| ≤ m) (hm : m ≤ 3) :
    |Real.sin u ^ 2 - u ^ 2| ≤ m ^ 3 ∧ |Real.sin v ^ 2 - v ^ 2| ≤ m ^ 3 ∧
      |Real.cos (u + v) * Real.sin u * Real.sin v - u * v| ≤ 7 * m ^ 3 := by
  have hm0 : 0 ≤ m := (abs_nonneg u).trans hu
  have one : ∀ x : ℝ, |x| ≤ m → |Real.sin x ^ 2 - x ^ 2| ≤ m ^ 3 := by
    intro x hx
    have he : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
      rw [abs_sub_comm]; exact Real.abs_sub_sin_le x
    have hs : |Real.sin x + x| ≤ 2 * |x| := by
      refine (abs_add_le _ _).trans ?_
      linarith [Real.abs_sin_le_abs (x := x)]
    have : Real.sin x ^ 2 - x ^ 2 = (Real.sin x - x) * (Real.sin x + x) := by ring
    rw [this, abs_mul]
    calc |Real.sin x - x| * |Real.sin x + x| ≤ (|x| ^ 3 / 6) * (2 * |x|) :=
          mul_le_mul he hs (abs_nonneg _) (by positivity)
      _ = |x| ^ 4 / 3 := by ring
      _ ≤ m ^ 3 := by
          have h1 : |x| ^ 4 ≤ m ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hx 4
          nlinarith [pow_nonneg hm0 3]
  refine ⟨one u hu, one v hv, ?_⟩
  have hcu : |Real.cos (u + v) - 1| ≤ 2 * m ^ 2 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := u + v)
    have h2 := Real.cos_le_one (u + v)
    have h3 : (u + v) ^ 2 ≤ 4 * m ^ 2 := by
      have := abs_le.1 hu; have := abs_le.1 hv; nlinarith
    rw [abs_le]; constructor <;> nlinarith
  have hsu : |Real.sin u * Real.sin v| ≤ m ^ 2 := by
    rw [abs_mul]
    calc _ ≤ m * m := mul_le_mul ((Real.abs_sin_le_abs).trans hu) ((Real.abs_sin_le_abs).trans hv)
          (abs_nonneg _) hm0
      _ = _ := by ring
  have e : Real.cos (u + v) * Real.sin u * Real.sin v - u * v =
      (Real.cos (u + v) - 1) * (Real.sin u * Real.sin v) +
        ((Real.sin u - u) * Real.sin v + u * (Real.sin v - v)) := by ring
  rw [e]
  have hA : |(Real.cos (u + v) - 1) * (Real.sin u * Real.sin v)| ≤ 6 * m ^ 3 := by
    rw [abs_mul]
    calc _ ≤ (2 * m ^ 2) * m ^ 2 := mul_le_mul hcu hsu (abs_nonneg _) (by positivity)
      _ = 2 * m * m ^ 3 := by ring
      _ ≤ 6 * m ^ 3 := by nlinarith [pow_nonneg hm0 3]
  have hu3 : |Real.sin u - u| ≤ m ^ 3 / 6 := by
    have : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
      rw [abs_sub_comm]; exact Real.abs_sub_sin_le u
    refine this.trans ?_
    have := pow_le_pow_left₀ (abs_nonneg _) hu 3
    linarith
  have hv3 : |Real.sin v - v| ≤ m ^ 3 / 6 := by
    have : |Real.sin v - v| ≤ |v| ^ 3 / 6 := by
      rw [abs_sub_comm]; exact Real.abs_sub_sin_le v
    refine this.trans ?_
    have := pow_le_pow_left₀ (abs_nonneg _) hv 3
    linarith
  have hB : |(Real.sin u - u) * Real.sin v + u * (Real.sin v - v)| ≤ m ^ 3 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have t1 : |Real.sin u - u| * |Real.sin v| ≤ (m ^ 3 / 6) * m :=
      mul_le_mul hu3 ((Real.abs_sin_le_abs).trans hv) (abs_nonneg _) (by positivity)
    have t2 : |u| * |Real.sin v - v| ≤ m * (m ^ 3 / 6) :=
      mul_le_mul hu hv3 (abs_nonneg _) hm0
    nlinarith [pow_nonneg hm0 3]
  have := abs_add_le ((Real.cos (u + v) - 1) * (Real.sin u * Real.sin v))
    ((Real.sin u - u) * Real.sin v + u * (Real.sin v - v))
  linarith

/-- Taylor: `|kswR(2πr, 2πs) − 4π²(a r² + 2c rs + b s²)| ≤ 2048 B t³` for `t = max ≤ 3/4`. -/
theorem ksw_R_taylor {a b c B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) {r s t : ℝ}
    (hr : |r| ≤ t) (hs : |s| ≤ t) (ht1 : t ≤ 3 / 4) :
    |kswR a b c (2 * Real.pi * r) (2 * Real.pi * s) -
        4 * Real.pi ^ 2 * (a * r ^ 2 + 2 * c * r * s + b * s ^ 2)| ≤ 2048 * B * t ^ 3 := by
  have hpi := Real.pi_pos
  have hp4 := Real.pi_lt_d2
  have ht0 : 0 ≤ t := (abs_nonneg r).trans hr
  have hB : 0 ≤ B := (abs_nonneg a).trans ha
  have hu : |Real.pi * r| ≤ Real.pi * t := by
    rw [abs_mul, abs_of_pos hpi]; gcongr
  have hv : |Real.pi * s| ≤ Real.pi * t := by
    rw [abs_mul, abs_of_pos hpi]; gcongr
  obtain ⟨h1, h2, h3⟩ := ksw_taylor_uv hu hv (m := Real.pi * t) (by nlinarith)
  unfold kswR
  have e1 : 2 * Real.pi * r / 2 = Real.pi * r := by ring
  have e2 : 2 * Real.pi * s / 2 = Real.pi * s := by ring
  have e3 : (2 * Real.pi * r + 2 * Real.pi * s) / 2 = Real.pi * r + Real.pi * s := by ring
  rw [e1, e2, e3]
  have e : 4 * (a * Real.sin (Real.pi * r) ^ 2 + b * Real.sin (Real.pi * s) ^ 2 +
      2 * c * Real.cos (Real.pi * r + Real.pi * s) * Real.sin (Real.pi * r) *
        Real.sin (Real.pi * s)) -
      4 * Real.pi ^ 2 * (a * r ^ 2 + 2 * c * r * s + b * s ^ 2) =
      4 * a * (Real.sin (Real.pi * r) ^ 2 - (Real.pi * r) ^ 2) +
      4 * b * (Real.sin (Real.pi * s) ^ 2 - (Real.pi * s) ^ 2) +
      8 * c * (Real.cos (Real.pi * r + Real.pi * s) * Real.sin (Real.pi * r) *
        Real.sin (Real.pi * s) - (Real.pi * r) * (Real.pi * s)) := by ring
  rw [e]
  set m := Real.pi * t with hm
  have hm3 : m ^ 3 ≤ 32 * t ^ 3 := by
    have : m ^ 3 = Real.pi ^ 3 * t ^ 3 := by rw [hm]; ring
    rw [this]
    have : Real.pi ^ 3 ≤ 32 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by positivity) |>.trans (by linarith)
  have t1 : |4 * a * (Real.sin (Real.pi * r) ^ 2 - (Real.pi * r) ^ 2)| ≤ 4 * B * m ^ 3 := by
    rw [abs_mul, show |4 * a| = 4 * |a| by rw [abs_mul]; norm_num]
    nlinarith [abs_nonneg a, abs_nonneg (Real.sin (Real.pi * r) ^ 2 - (Real.pi * r) ^ 2),
      pow_nonneg (mul_nonneg hpi.le ht0) 3]
  have t2 : |4 * b * (Real.sin (Real.pi * s) ^ 2 - (Real.pi * s) ^ 2)| ≤ 4 * B * m ^ 3 := by
    rw [abs_mul, show |4 * b| = 4 * |b| by rw [abs_mul]; norm_num]
    nlinarith [abs_nonneg b, abs_nonneg (Real.sin (Real.pi * s) ^ 2 - (Real.pi * s) ^ 2),
      pow_nonneg (mul_nonneg hpi.le ht0) 3]
  have t3 : |8 * c * (Real.cos (Real.pi * r + Real.pi * s) * Real.sin (Real.pi * r) *
        Real.sin (Real.pi * s) - (Real.pi * r) * (Real.pi * s))| ≤ 56 * B * m ^ 3 := by
    rw [abs_mul, show |8 * c| = 8 * |c| by rw [abs_mul]; norm_num]
    nlinarith [abs_nonneg c, abs_nonneg (Real.cos (Real.pi * r + Real.pi * s) *
      Real.sin (Real.pi * r) * Real.sin (Real.pi * s) - (Real.pi * r) * (Real.pi * s)),
      pow_nonneg (mul_nonneg hpi.le ht0) 3]
  have := abs_add_le (4 * a * (Real.sin (Real.pi * r) ^ 2 - (Real.pi * r) ^ 2) +
      4 * b * (Real.sin (Real.pi * s) ^ 2 - (Real.pi * s) ^ 2))
    (8 * c * (Real.cos (Real.pi * r + Real.pi * s) * Real.sin (Real.pi * r) *
        Real.sin (Real.pi * s) - (Real.pi * r) * (Real.pi * s)))
  have := abs_add_le (4 * a * (Real.sin (Real.pi * r) ^ 2 - (Real.pi * r) ^ 2))
    (4 * b * (Real.sin (Real.pi * s) ^ 2 - (Real.pi * s) ^ 2))
  nlinarith [mul_nonneg hB (pow_nonneg ht0 3)]

end

end TiltedIsing.KSWDraft

