-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWColumnIdentities
public import TiltedIsing.Impl.KSW.KSWLogBound

/-! # KSW Lemma 6.4, part 1: the column function `(G+δ)` as a smooth function of `|r|`

For a symmetric `A` with `det A ≥ 0`, `δ(θ) = √(G² − |β|²) = 2 |sin(θ/2)| √(det A + (A₀₀−A₀₁)² sin²(θ/2))`
(from `ksw_disc_closed`), so that `G + δ` at `θ = 2πr` equals `kswAp A |r|` with
`kswAp A r = G(2πr) + 2 sin(πr) √(kswSqB A r)`, a smooth function of `r` when `det A > 0`
(one-sided smoothness of `log (G+δ)` at the kink `r = 0`). Uniform global derivative bounds of
orders `1,…,4` for `A ∈ kswPDSet c B`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix ContDiff

noncomputable section

/-- `det A + (A₀₀−A₀₁)² sin²(πr)`, written with `cos (2πr)`. -/
def kswSqB (A : Hessian) (r : ℝ) : ℝ :=
  A.det + (A 0 0 - A 0 1) ^ 2 / 2 - (A 0 0 - A 0 1) ^ 2 / 2 * Real.cos (2 * Real.pi * r)

/-- `√(kswSqB A r)`. -/
def kswGg (A : Hessian) (r : ℝ) : ℝ := Real.sqrt (kswSqB A r)

/-- `2 sin(πr)`. -/
def kswS2 (r : ℝ) : ℝ := 2 * Real.sin (Real.pi * r)

/-- `G(2πr)`. -/
def kswGf (A : Hessian) (r : ℝ) : ℝ :=
  A 1 1 + (A 0 0 - A 0 1) * (1 - Real.cos (2 * Real.pi * r))

/-- `a_A(r) = G(2πr) + 2 sin(πr) √(det A + (A₀₀−A₀₁)² sin²(πr))`; equals `(G+δ)(2π|r|)`. -/
def kswAp (A : Hessian) (r : ℝ) : ℝ := kswGf A r + kswS2 r * kswGg A r

theorem kswAp_eq (A : Hessian) : kswAp A = kswGf A + kswS2 * kswGg A := rfl

theorem ksw_sqB_eq (A : Hessian) (r : ℝ) :
    kswSqB A r = A.det + (A 0 0 - A 0 1) ^ 2 * Real.sin (Real.pi * r) ^ 2 := by
  unfold kswSqB
  have : Real.cos (2 * Real.pi * r) = 1 - 2 * Real.sin (Real.pi * r) ^ 2 := by
    rw [show 2 * Real.pi * r = 2 * (Real.pi * r) by ring, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * r)]
  rw [this]; ring

theorem ksw_sqB_ge {A : Hessian} {r : ℝ} : A.det ≤ kswSqB A r := by
  rw [ksw_sqB_eq]; nlinarith [sq_nonneg (A 0 0 - A 0 1), sq_nonneg (Real.sin (Real.pi * r))]

theorem ksw_sqB_even (A : Hessian) (r : ℝ) : kswSqB A (-r) = kswSqB A r := by
  unfold kswSqB
  rw [show 2 * Real.pi * -r = -(2 * Real.pi * r) by ring, Real.cos_neg]

theorem ksw_Gf_even (A : Hessian) (r : ℝ) : kswGf A (-r) = kswGf A r := by
  unfold kswGf
  rw [show 2 * Real.pi * -r = -(2 * Real.pi * r) by ring, Real.cos_neg]

/-- Closed form of `δ` (from `ksw_disc_closed`): `δ(2πr) = 2 |sin(πr)| √(det + D² sin²(πr))`. -/
theorem ksw_delta_closed {A : Hessian} (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (r : ℝ) :
    kswDelta A (2 * Real.pi * r) = 2 * |Real.sin (Real.pi * r)| * kswGg A r := by
  unfold kswDelta kswGg
  rw [ksw_disc_closed hs]
  have hb : 0 ≤ kswSqB A r := hdet.trans ksw_sqB_ge
  have h1 : 1 - Real.cos (2 * Real.pi * r) = 2 * Real.sin (Real.pi * r) ^ 2 := by
    rw [show 2 * Real.pi * r = 2 * (Real.pi * r) by ring, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * r)]
  have h2 : (1 - Real.cos (2 * Real.pi * r)) *
      (2 * A.det + (A 0 0 - A 0 1) ^ 2 * (1 - Real.cos (2 * Real.pi * r))) =
      (2 * |Real.sin (Real.pi * r)|) ^ 2 * kswSqB A r := by
    rw [h1, ksw_sqB_eq, mul_pow, sq_abs]; ring
  rw [h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- `G + δ` at `θ = 2πr`, `|r| ≤ 1`, equals the smooth function `kswAp A` at `|r|`. -/
theorem ksw_G_add_delta {A : Hessian} (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) {r : ℝ}
    (hr : |r| ≤ 1) :
    kswG A (2 * Real.pi * r) + kswDelta A (2 * Real.pi * r) = kswAp A |r| := by
  rw [ksw_delta_closed hs hdet]
  have hsin : |Real.sin (Real.pi * r)| = Real.sin (Real.pi * |r|) := by
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by positivity) (by nlinarith [Real.pi_pos, abs_of_nonneg h]))]
    · rw [abs_of_nonpos h, show Real.pi * -r = -(Real.pi * r) by ring, Real.sin_neg,
        abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
          (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, abs_of_nonpos h]))]
  have hg : kswGg A r = kswGg A |r| := by
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; unfold kswGg; rw [ksw_sqB_even]
  have hG : kswG A (2 * Real.pi * r) = kswGf A |r| := by
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h]; unfold kswG kswGf; ring_nf
    · rw [abs_of_nonpos h, ksw_Gf_even]; unfold kswG kswGf; ring_nf
  rw [hG, hsin, hg, kswAp, kswS2]

section Smooth

variable {A : Hessian}

theorem ksw_sqB_pos (hdet : 0 < A.det) (r : ℝ) : 0 < kswSqB A r :=
  lt_of_lt_of_le hdet ksw_sqB_ge

theorem ksw_contDiff_sqB (A : Hessian) : ContDiff ℝ ∞ (kswSqB A) := by
  unfold kswSqB; fun_prop

theorem ksw_contDiff_Gg (hdet : 0 < A.det) : ContDiff ℝ ∞ (kswGg A) :=
  (ksw_contDiff_sqB A).sqrt (fun r => (ksw_sqB_pos hdet r).ne')

theorem ksw_contDiff_Gf (A : Hessian) : ContDiff ℝ ∞ (kswGf A) := by
  unfold kswGf; fun_prop

theorem ksw_contDiff_S2 : ContDiff ℝ ∞ kswS2 := by
  unfold kswS2; fun_prop

theorem ksw_contDiff_Ap (hdet : 0 < A.det) : ContDiff ℝ ∞ (kswAp A) := by
  rw [kswAp_eq]
  exact (ksw_contDiff_Gf A).add (ksw_contDiff_S2.mul (ksw_contDiff_Gg hdet))

end Smooth

section Bounds

theorem ksw_cd {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) : ContDiffAt ℝ n f x :=
  (h.of_le (by exact_mod_cast le_top)).contDiffAt

theorem ksw_abs_iter_sin (κ : ℝ) (i : ℕ) (r : ℝ) :
    |iteratedDeriv i (fun x => Real.sin (κ * x)) r| ≤ |κ| ^ i := by
  rw [iteratedDeriv_comp_const_mul Real.contDiff_sin κ, abs_mul, abs_pow]
  calc |κ| ^ i * |iteratedDeriv i Real.sin (κ * r)| ≤ |κ| ^ i * 1 := by
        gcongr; exact Real.abs_iteratedDeriv_sin_le_one i _
    _ = _ := mul_one _

/-- Derivatives `j ≥ 1` of `p + q cos(κ r)`. -/
theorem ksw_abs_iter_cosform (p q κ : ℝ) {j : ℕ} (hj : 1 ≤ j) (r : ℝ) :
    |iteratedDeriv j (fun x => p + q * Real.cos (κ * x)) r| ≤ |q| * |κ| ^ j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd : deriv (fun x => p + q * Real.cos (κ * x)) = fun x => (-(q * κ)) * Real.sin (κ * x) := by
    funext x
    have h1 : HasDerivAt (fun x => Real.cos (κ * x)) (-Real.sin (κ * x) * κ) x := by
      simpa using ((hasDerivAt_id x).const_mul κ).cos
    have := (h1.const_mul q).const_add p
    rw [this.deriv]; ring
  rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, abs_mul, abs_neg, abs_mul]
  calc |q| * |κ| * |iteratedDeriv i (fun x => Real.sin (κ * x)) r| ≤ |q| * |κ| * |κ| ^ i := by
        gcongr; exact ksw_abs_iter_sin κ i r
    _ = _ := by ring

theorem ksw_leibniz_bound {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {P Q : ℝ}
    (hP : ∀ i ≤ 4, ∀ x, |iteratedDeriv i f x| ≤ P) (hQ : ∀ i ≤ 4, ∀ x, |iteratedDeriv i g x| ≤ Q)
    {j : ℕ} (hj : j ≤ 4) (x : ℝ) : |iteratedDeriv j (f * g) x| ≤ 16 * (P * Q) := by
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP 0 (by norm_num) 0)
  have hQ0 : 0 ≤ Q := (abs_nonneg _).trans (hQ 0 (by norm_num) 0)
  rw [iteratedDeriv_mul (ksw_cd hf j x) (ksw_cd hg j x)]
  calc |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i f x *
        iteratedDeriv (j - i) g x|
      ≤ ∑ i ∈ Finset.range (j + 1), |(j.choose i : ℝ) * iteratedDeriv i f x *
        iteratedDeriv (j - i) g x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (P * Q) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
        rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hP i (by omega) x) (hQ (j - i) (by omega) x) (abs_nonneg _) hP0)
          (Nat.cast_nonneg _)
    _ = 2 ^ j * (P * Q) := by
        rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose j
    _ ≤ 16 * (P * Q) := by
        gcongr
        calc (2 : ℝ) ^ j ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hj
          _ = 16 := by norm_num

/-- Square-root chain estimates constants. -/
def kswC1 (m Bb : ℝ) : ℝ := Bb / (2 * m)
def kswC2 (m Bb : ℝ) : ℝ := (Bb + 2 * kswC1 m Bb ^ 2) / (2 * m)
def kswC3 (m Bb : ℝ) : ℝ := (Bb + 6 * (kswC1 m Bb * kswC2 m Bb)) / (2 * m)
def kswC4 (m Bb : ℝ) : ℝ :=
  (Bb + 8 * (kswC1 m Bb * kswC3 m Bb) + 6 * kswC2 m Bb ^ 2) / (2 * m)
def kswCs (m Bb : ℝ) : ℝ := kswC1 m Bb + kswC2 m Bb + kswC3 m Bb + kswC4 m Bb

theorem ksw_div_step {g0 x T bj Bb Tb m : ℝ} (hm : 0 < m) (hg : m ≤ g0)
    (hE : 2 * g0 * x + T = bj) (hb : |bj| ≤ Bb) (hT : |T| ≤ Tb) : |x| ≤ (Bb + Tb) / (2 * m) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : |2 * g0 * x| ≤ Bb + Tb := by
    have : 2 * g0 * x = bj - T := by linarith
    rw [this]; exact (abs_sub _ _).trans (add_le_add hb hT)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by linarith)] at h1
  nlinarith [abs_nonneg x]

theorem ksw_sqrt_iter {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) {m Bb : ℝ} (hm : 0 < m) (hBb : 0 ≤ Bb)
    (hbl : ∀ r, m ^ 2 ≤ b r)
    (hbd : ∀ j, 1 ≤ j → j ≤ 4 → ∀ r, |iteratedDeriv j b r| ≤ Bb) :
    ContDiff ℝ ∞ (fun x => Real.sqrt (b x)) ∧
    ∀ j, 1 ≤ j → j ≤ 4 → ∀ r, |iteratedDeriv j (fun x => Real.sqrt (b x)) r| ≤ kswCs m Bb := by
  have hpos : ∀ r, b r ≠ 0 := fun r => (lt_of_lt_of_le (by positivity) (hbl r)).ne'
  have hg : ContDiff ℝ ∞ (fun x => Real.sqrt (b x)) := hb.sqrt hpos
  set g : ℝ → ℝ := fun x => Real.sqrt (b x) with hgdef
  have hgm : ∀ r, m ≤ g r := fun r => Real.le_sqrt_of_sq_le (hbl r)
  have hgg : g * g = b := by
    funext x
    have : 0 ≤ b x := (by positivity : 0 ≤ m ^ 2).trans (hbl x)
    simp [hgdef, Real.mul_self_sqrt this]
  have hC1 : 0 ≤ kswC1 m Bb := by unfold kswC1; positivity
  have hC2 : 0 ≤ kswC2 m Bb := by unfold kswC2; positivity
  have hC3 : 0 ≤ kswC3 m Bb := by unfold kswC3; positivity
  have hC4 : 0 ≤ kswC4 m Bb := by unfold kswC4; positivity
  have hex : ∀ j, j ≤ 4 → ∀ r, iteratedDeriv j b r = ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * iteratedDeriv i g r * iteratedDeriv (j - i) g r := by
    intro j _ r
    rw [← hgg, iteratedDeriv_mul (ksw_cd hg j r) (ksw_cd hg j r)]
  refine ⟨hg, ?_⟩
  intro j hj1 hj4 r
  have e1 := hex 1 (by norm_num) r
  have e2 := hex 2 (by norm_num) r
  have e3 := hex 3 (by norm_num) r
  have e4 := hex 4 (by norm_num) r
  simp [Finset.sum_range_succ, Nat.choose] at e1 e2 e3 e4
  have hb1 : |deriv b r| ≤ Bb := by
    have := hbd 1 le_rfl (by norm_num) r
    rwa [iteratedDeriv_one] at this
  set g0 := g r
  set g1 := deriv g r
  set g2 := iteratedDeriv 2 g r
  set g3 := iteratedDeriv 3 g r
  set g4 := iteratedDeriv 4 g r
  have s1 : |g1| ≤ kswC1 m Bb := by
    have := ksw_div_step (x := g1) (T := 0) (Tb := 0) hm (hgm r) (by linarith) hb1 (by simp)
    simpa [kswC1] using this
  have s2 : |g2| ≤ kswC2 m Bb := by
    have := ksw_div_step (x := g2) (T := 2 * g1 ^ 2) (Tb := 2 * kswC1 m Bb ^ 2) hm (hgm r)
      (by linarith) (hbd 2 (by norm_num) (by norm_num) r)
      (by rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; gcongr)
    simpa [kswC2] using this
  have s3 : |g3| ≤ kswC3 m Bb := by
    have := ksw_div_step (x := g3) (T := 6 * (g1 * g2)) (Tb := 6 * (kswC1 m Bb * kswC2 m Bb)) hm
      (hgm r) (by linarith) (hbd 3 (by norm_num) (by norm_num) r)
      (by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; gcongr)
    simpa [kswC3] using this
  have s4 : |g4| ≤ kswC4 m Bb := by
    have := ksw_div_step (x := g4) (T := 8 * (g1 * g3) + 6 * g2 ^ 2)
      (Tb := 8 * (kswC1 m Bb * kswC3 m Bb) + 6 * kswC2 m Bb ^ 2) hm (hgm r)
      (by linarith) (hbd 4 (by norm_num) le_rfl r)
      (by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; gcongr
        · rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; gcongr)
    simpa [kswC4, add_assoc] using this
  unfold kswCs
  interval_cases j
  · rw [iteratedDeriv_one]; linarith
  · linarith
  · linarith
  · linarith

end Bounds

section ApBounds

theorem ksw_Cs_nonneg {m Bb : ℝ} (hm : 0 < m) (hBb : 0 ≤ Bb) : 0 ≤ kswCs m Bb := by
  have hC1 : 0 ≤ kswC1 m Bb := by unfold kswC1; positivity
  have hC2 : 0 ≤ kswC2 m Bb := by unfold kswC2; positivity
  have hC3 : 0 ≤ kswC3 m Bb := by unfold kswC3; positivity
  have hC4 : 0 ≤ kswC4 m Bb := by unfold kswC4; positivity
  unfold kswCs; linarith

theorem ksw_two_pi_pow_le (j : ℕ) (hj : j ≤ 4) : |2 * Real.pi| ^ j ≤ 4096 := by
  rw [abs_of_pos (by positivity)]
  have h8 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  calc (2 * Real.pi) ^ j ≤ 8 ^ j := by gcongr
    _ ≤ 8 ^ 4 := pow_le_pow_right₀ (by norm_num) hj
    _ = 4096 := by norm_num

/-- Uniform (global) derivative bounds of orders `1,…,4` of `kswAp A`, `A ∈ kswPDSet c B`. -/
theorem ksw_Ap_bounds {c : ℝ} (B : ℝ) (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ A ∈ kswPDSet c B, ∀ j, 1 ≤ j → j ≤ 4 → ∀ r,
      |iteratedDeriv j (kswAp A) r| ≤ M := by
  set Bb : ℝ := 8192 * B ^ 2 with hBb
  set Q : ℝ := 3 * |B| + kswCs c Bb with hQ
  have hBb0 : 0 ≤ Bb := by positivity
  have hCs := ksw_Cs_nonneg hc hBb0
  refine ⟨8192 * |B| + 16 * (512 * Q), by positivity, ?_⟩
  intro A hA j hj1 hj4 r
  have hdet : c ^ 2 ≤ A.det := ksw_pd_det hc hA
  have hdet0 : 0 < A.det := lt_of_lt_of_le (by positivity) hdet
  have hAB := hA.2.1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hAB 0 0)
  have hBabs : |B| = B := abs_of_nonneg hB0
  set D : ℝ := A 0 0 - A 0 1 with hD
  have hDb : |D| ≤ 2 * B := by
    have h1 := hAB 0 0
    have h2 := hAB 0 1
    calc |D| ≤ |A 0 0| + |A 0 1| := abs_sub _ _
      _ ≤ 2 * B := by linarith
  have hD2 : D ^ 2 ≤ 4 * B ^ 2 := by
    have := sq_le_sq' (by linarith [abs_le.mp hDb]) (abs_le.mp hDb).2
    nlinarith [this]
  -- the pieces
  have hGf : kswGf A = fun x => (A 1 1 + D) + (-D) * Real.cos (2 * Real.pi * x) := by
    funext x; unfold kswGf; rw [hD]; ring
  have hSq : kswSqB A = fun x => (A.det + D ^ 2 / 2) + (-(D ^ 2 / 2)) * Real.cos (2 * Real.pi * x) := by
    funext x; unfold kswSqB; rw [hD]; ring
  have hGfb : ∀ i, 1 ≤ i → i ≤ 4 → ∀ x, |iteratedDeriv i (kswGf A) x| ≤ 8192 * B := by
    intro i hi1 hi4 x
    rw [hGf]
    refine (ksw_abs_iter_cosform _ _ _ hi1 x).trans ?_
    rw [abs_neg]
    calc |D| * |2 * Real.pi| ^ i ≤ (2 * B) * 4096 := by
          gcongr
          exact ksw_two_pi_pow_le i hi4
      _ = 8192 * B := by ring
  have hSqb : ∀ i, 1 ≤ i → i ≤ 4 → ∀ x, |iteratedDeriv i (kswSqB A) x| ≤ Bb := by
    intro i hi1 hi4 x
    rw [hSq]
    refine (ksw_abs_iter_cosform _ _ _ hi1 x).trans ?_
    rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg D)]
    calc D ^ 2 / 2 * |2 * Real.pi| ^ i ≤ (2 * B ^ 2) * 4096 := by
          gcongr
          · linarith
          · exact ksw_two_pi_pow_le i hi4
      _ = Bb := by rw [hBb]; ring
  have hSql : ∀ x, c ^ 2 ≤ kswSqB A x := fun x => hdet.trans ksw_sqB_ge
  obtain ⟨hgcd, hgb⟩ := ksw_sqrt_iter (ksw_contDiff_sqB A) hc hBb0 hSql hSqb
  have hgcd' : ContDiff ℝ ∞ (kswGg A) := hgcd
  -- bound on g itself
  have hg0 : ∀ x, |kswGg A x| ≤ 3 * B := by
    intro x
    have hb0 : 0 ≤ kswSqB A x := (by positivity : (0 : ℝ) ≤ c ^ 2).trans (hSql x)
    have hdetB : A.det ≤ B ^ 2 := by
      rw [Matrix.det_fin_two]
      have h1 := abs_le.mp (hAB 0 0)
      have h2 := abs_le.mp (hAB 1 1)
      nlinarith [sq_nonneg (A 0 1), sq_nonneg (A 1 0), hA.1, mul_self_nonneg (A 0 1)]
    have hbb : kswSqB A x ≤ 9 * B ^ 2 := by
      rw [ksw_sqB_eq]
      nlinarith [Real.sin_sq_le_one (Real.pi * x), sq_nonneg (Real.sin (Real.pi * x)),
        mul_le_mul_of_nonneg_left (Real.sin_sq_le_one (Real.pi * x)) (sq_nonneg D)]
    unfold kswGg
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (kswSqB A x) ≤ Real.sqrt ((3 * B) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = 3 * B := Real.sqrt_sq (by positivity)
  have hgQ : ∀ i ≤ 4, ∀ x, |iteratedDeriv i (kswGg A) x| ≤ Q := by
    intro i hi x
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp only [iteratedDeriv_zero]
      have := hg0 x; rw [hQ, hBabs]; linarith
    · have h1 : |iteratedDeriv i (kswGg A) x| ≤ kswCs c Bb := hgb i hpos hi x
      have h2 : 0 ≤ |B| := abs_nonneg B
      rw [hQ]; linarith
  have hSP : ∀ i ≤ 4, ∀ x, |iteratedDeriv i kswS2 x| ≤ 512 := by
    intro i hi x
    have e : kswS2 = fun y => 2 * Real.sin (Real.pi * y) := rfl
    rw [e, iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := ksw_abs_iter_sin Real.pi i x
    rw [abs_of_pos Real.pi_pos] at h1
    have h2 : Real.pi ^ i ≤ 4 ^ i := by gcongr; exact Real.pi_lt_four.le
    have h3 : (4 : ℝ) ^ i ≤ 4 ^ 4 := pow_le_pow_right₀ (by norm_num) hi
    nlinarith
  have hprod := ksw_leibniz_bound ksw_contDiff_S2 hgcd' hSP hgQ (j := j) hj4 r
  have hmul : ContDiffAt ℝ j (kswS2 * kswGg A) r := ksw_cd (ksw_contDiff_S2.mul hgcd') j r
  rw [kswAp_eq, iteratedDeriv_add (ksw_cd (ksw_contDiff_Gf A) j r) hmul]
  refine (abs_add_le _ _).trans ?_
  have := hGfb j hj1 hj4 r
  rw [hBabs]; linarith

end ApBounds

end

end TiltedIsing.KSWDraft

