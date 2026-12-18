-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWPiThetaColumn
public import TiltedIsing.Impl.KSW.KSWPiCtsLog

/-! # KSW Lemma 6.5, part 3: expansion of `u(r)`

`u(r) = −β(e^{2πir})/(G+δ)(2πr) = N(r)/a(r)`, `N(r) = A₁₁ − A₀₁ + A₀₁ e^{2πir}`, and
`λ_A = 2πi (A₀₁ + i √det A)/A₁₁` (`= −2πi · conj (shape A)`). We prove `‖u e^{−λ r} − 1‖ ≤ M r²`
on `[0, r₁]`, uniformly over `kswPDSet c B`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set
open scoped Classical Matrix ContDiff

noncomputable section

/-- Second-order Taylor bound for a complex-valued `C²` function vanishing to second order at `0`. -/
theorem ksw_taylor2_c {F F1 F2 : ℝ → ℂ} {M R : ℝ} (hF : ∀ x, HasDerivAt F (F1 x) x)
    (hF1 : ∀ x, HasDerivAt F1 (F2 x) x) (h0 : F 0 = 0) (h10 : F1 0 = 0)
    (hM : ∀ x ∈ Icc 0 R, ‖F2 x‖ ≤ M) : ∀ r ∈ Icc 0 R, ‖F r‖ ≤ M * r ^ 2 := by
  have h1 : ∀ x ∈ Icc 0 R, ‖F1 x‖ ≤ M * x := by
    intro x hx
    have hB : ∀ y : ℝ, HasDerivAt (fun x : ℝ => M * x) M y := fun y => by
      simpa using (hasDerivAt_id y).const_mul M
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := F1) (f' := F2) (a := 0)
      (b := R) (B := fun x => M * x) (B' := fun _ => M)
      (fun x _ => (hF1 x).continuousAt.continuousWithinAt)
      (fun x _ => (hF1 x).hasDerivWithinAt)
      (by simp [h10]) hB
      (fun x hx => hM x ⟨hx.1, hx.2.le⟩) hx
    exact this
  intro r hr
  have hB : ∀ y : ℝ, HasDerivAt (fun x : ℝ => M * x ^ 2 / 2) (M * y) y := fun y => by
    simpa using (((hasDerivAt_pow 2 y).const_mul M).div_const 2).congr_deriv (by simp; ring)
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := F) (f' := F1) (a := 0)
    (b := R) (B := fun x => M * x ^ 2 / 2) (B' := fun x => M * x)
    (fun x _ => (hF x).continuousAt.continuousWithinAt)
    (fun x _ => (hF x).hasDerivWithinAt)
    (by simp [h0]) hB
    (fun x hx => h1 x ⟨hx.1, hx.2.le⟩) hr
  have hM0 : 0 ≤ M := by
    have := hM 0 ⟨le_rfl, hr.1.trans hr.2⟩
    exact (norm_nonneg _).trans this
  nlinarith [sq_nonneg r]

/-- `λ_A = 2πi (A₀₁ + i √det A)/A₁₁`. -/
def kswLam (A : Hessian) : ℂ :=
  2 * Real.pi * Complex.I * ((A 0 1 : ℂ) + Complex.I * (Real.sqrt A.det : ℂ)) / (A 1 1 : ℂ)

/-- `N(x) = A₁₁ − A₀₁ + A₀₁ e^{2πix}`: the numerator of `u`. -/
def kswN (A : Hessian) (x : ℝ) : ℂ :=
  (A 1 1 : ℂ) - (A 0 1 : ℂ) + (A 0 1 : ℂ) * kswCirc (2 * Real.pi * x)

theorem ksw_norm_circ (θ : ℝ) : ‖kswCirc θ‖ = 1 := by
  simp [kswCirc, Complex.norm_exp_ofReal_mul_I]

theorem kswLam_re {A : Hessian} (h : A 1 1 ≠ 0) : (kswLam A).re = -(2 * Real.pi * Real.sqrt A.det / A 1 1) := by
  have : kswLam A = ((-(2 * Real.pi * Real.sqrt A.det / A 1 1) : ℝ) : ℂ) +
      ((2 * Real.pi * A 0 1 / A 1 1 : ℝ) : ℂ) * Complex.I := by
    unfold kswLam
    have h' : (A 1 1 : ℂ) ≠ 0 := by exact_mod_cast h
    push_cast
    field_simp
    linear_combination (Real.sqrt A.det : ℂ) * Complex.I_mul_I
  rw [this]; simp

theorem kswLam_norm_le {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) :
    ‖kswLam A‖ ≤ 4 * Real.pi * B / c := by
  have h11 := (ksw_pd_diag hA).2
  have hdet := ksw_pd_det_le hc hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hA.2.1 0 0)
  have hsq : Real.sqrt A.det ≤ B := by
    calc Real.sqrt A.det ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hdet
      _ = B := Real.sqrt_sq hB0
  have h01 : |A 0 1| ≤ B := hA.2.1 0 1
  have hnum : ‖2 * (Real.pi : ℂ) * Complex.I * ((A 0 1 : ℂ) + Complex.I * (Real.sqrt A.det : ℂ))‖ ≤
      4 * Real.pi * B := by
    rw [norm_mul, norm_mul, Complex.norm_I]
    have h2 : ‖(2 : ℂ) * (Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul]; simp [abs_of_pos Real.pi_pos]
    have h3 : ‖(A 0 1 : ℂ) + Complex.I * (Real.sqrt A.det : ℂ)‖ ≤ 2 * B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith
    rw [h2, mul_one]
    nlinarith [Real.pi_pos]
  have hden : ‖(A 1 1 : ℂ)‖ = A 1 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  unfold kswLam
  rw [norm_div, hden]
  calc _ ≤ 4 * Real.pi * B / A 1 1 := by gcongr; linarith
    _ ≤ 4 * Real.pi * B / c := by
        gcongr

theorem ksw_U_eq {A : Hessian} (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) {r : ℝ} (hr : |r| ≤ 1) :
    kswU A (2 * Real.pi * r) = kswN A r / (kswAp A |r| : ℂ) := by
  rw [kswU, ← ksw_G_add_delta hs hdet hr]
  have : -kswBeta A (kswCirc (2 * Real.pi * r)) = kswN A r := by
    simp only [kswBeta, kswN]; ring
  rw [this]

theorem ksw_circ_deriv (x : ℝ) :
    HasDerivAt (fun x : ℝ => kswCirc (2 * Real.pi * x))
      (kswCirc (2 * Real.pi * x) * (2 * Real.pi * Complex.I)) x := by
  have h : HasDerivAt (fun x : ℝ => ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      ((2 * Real.pi : ℝ) * Complex.I) x := by
    have := ((hasDerivAt_id (x : ℝ)).const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I
    simpa using this
  have := h.cexp
  unfold kswCirc
  convert this using 1
  push_cast
  rfl

theorem ksw_N_deriv (A : Hessian) (x : ℝ) :
    HasDerivAt (kswN A) ((A 0 1 : ℂ) * (2 * Real.pi * Complex.I) * kswCirc (2 * Real.pi * x)) x := by
  have := ((ksw_circ_deriv x).const_mul (A 0 1 : ℂ)).const_add ((A 1 1 : ℂ) - (A 0 1 : ℂ))
  refine (this.congr_deriv (by ring)).congr_of_eventuallyEq ?_ |>.congr_deriv rfl
  exact Filter.Eventually.of_forall (fun y => rfl)

theorem ksw_N_deriv2 (A : Hessian) (x : ℝ) :
    HasDerivAt (fun x => (A 0 1 : ℂ) * (2 * Real.pi * Complex.I) * kswCirc (2 * Real.pi * x))
      ((A 0 1 : ℂ) * (2 * Real.pi * Complex.I) ^ 2 * kswCirc (2 * Real.pi * x)) x := by
  have := (ksw_circ_deriv x).const_mul ((A 0 1 : ℂ) * (2 * Real.pi * Complex.I))
  exact this.congr_deriv (by ring)

theorem ksw_norm_N_le {c B : ℝ} {A : Hessian} (hA : A ∈ kswPDSet c B) (x : ℝ) :
    ‖kswN A x‖ ≤ 3 * B := by
  have h1 : |A 1 1| ≤ B := hA.2.1 1 1
  have h0 : |A 0 1| ≤ B := hA.2.1 0 1
  have e1 : ‖(A 1 1 : ℂ)‖ ≤ B := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h1
  have e0 : ‖(A 0 1 : ℂ)‖ ≤ B := by rw [Complex.norm_real, Real.norm_eq_abs]; exact h0
  have h2 := norm_add_le ((A 1 1 : ℂ) - (A 0 1 : ℂ)) ((A 0 1 : ℂ) * kswCirc (2 * Real.pi * x))
  have h3 := norm_sub_le (A 1 1 : ℂ) (A 0 1 : ℂ)
  rw [norm_mul, ksw_norm_circ, mul_one] at h2
  unfold kswN
  linarith

theorem ksw_u_expand {c : ℝ} (B : ℝ) (hc : 0 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ A ∈ kswPDSet c B, ∀ r : ℝ, 0 ≤ r → r ≤ kswR1 c B →
      ‖kswU A (2 * Real.pi * r) * Complex.exp (-(kswLam A) * r) - 1‖ ≤ M * r ^ 2 := by
  obtain ⟨Ma, hMa0, hMa⟩ := ksw_Ap_bounds B hc
  set Λ : ℝ := 4 * Real.pi * B / c with hΛ
  set MF : ℝ := 3 * (4 * Real.pi ^ 2 * B + 2 * Λ * (2 * Real.pi * B) + Λ ^ 2 * (3 * B)) + Ma with hMF
  have hπ := Real.pi_pos
  refine ⟨2 * |MF| / c, by positivity, ?_⟩
  intro A hA r hr0 hr1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hA.2.1 0 0)
  have hΛ0 : 0 ≤ Λ := by positivity
  have hMF0 : 0 ≤ MF := by positivity
  rw [abs_of_nonneg hMF0]
  obtain ⟨hs, hdet, -⟩ := ksw_column_hyps hc hA 0
  have hdetpos : 0 < A.det := lt_of_lt_of_le (by positivity) (ksw_pd_det hc hA)
  have h11 := (ksw_pd_diag hA).2
  have hr1' := ksw_R1_le hc hA
  have hCD := ksw_contDiff_Ap (A := A) hdetpos
  rw [contDiff_infty_iff_deriv] at hCD
  obtain ⟨hD1, hCD'⟩ := hCD
  have hD2 : Differentiable ℝ (deriv (kswAp A)) := (contDiff_infty_iff_deriv.1 hCD').1
  set lam := kswLam A with hlam
  set E : ℝ → ℂ := fun x => Complex.exp (-lam * (x : ℂ)) with hEdef
  have hE : ∀ x, HasDerivAt E (-lam * E x) x := by
    intro x
    have := (((hasDerivAt_id x).ofReal_comp.const_mul (-lam))).cexp
    simpa [hEdef] using this.congr_deriv (by simp [mul_comm])
  have hlamN : ‖lam‖ ≤ Λ := kswLam_norm_le hc hA
  set N1 : ℝ → ℂ := fun x => (A 0 1 : ℂ) * (2 * Real.pi * Complex.I) * kswCirc (2 * Real.pi * x)
    with hN1
  set N2 : ℝ → ℂ := fun x => (A 0 1 : ℂ) * (2 * Real.pi * Complex.I) ^ 2 * kswCirc (2 * Real.pi * x)
    with hN2
  set F : ℝ → ℂ := fun x => kswN A x * E x - (kswAp A x : ℂ) with hF
  set F1 : ℝ → ℂ := fun x => (N1 x - lam * kswN A x) * E x - ((deriv (kswAp A) x : ℝ) : ℂ) with hF1
  set F2 : ℝ → ℂ := fun x => (N2 x - 2 * lam * N1 x + lam ^ 2 * kswN A x) * E x -
    ((deriv (deriv (kswAp A)) x : ℝ) : ℂ) with hF2
  have hFd : ∀ x, HasDerivAt F (F1 x) x := by
    intro x
    have h := ((ksw_N_deriv A x).mul (hE x)).sub (hD1 x).hasDerivAt.ofReal_comp
    refine h.congr_deriv ?_
    simp only [hF1, hN1]; ring
  have hF1d : ∀ x, HasDerivAt F1 (F2 x) x := by
    intro x
    have hP := (ksw_N_deriv2 A x).sub ((ksw_N_deriv A x).const_mul lam)
    have h := (hP.mul (hE x)).sub (hD2 x).hasDerivAt.ofReal_comp
    refine h.congr_deriv ?_
    simp only [hF2, hN1, hN2, Pi.sub_apply]; ring
  have hcirc0 : kswCirc (2 * Real.pi * 0) = 1 := by simp [kswCirc]
  have hN0 : kswN A 0 = (A 1 1 : ℂ) := by simp [kswN, kswCirc]
  have hF0 : F 0 = 0 := by
    simp only [hF, hEdef, hN0, ksw_Ap_zero]; simp
  have hlamA : lam * (A 1 1 : ℂ) = 2 * Real.pi * Complex.I * ((A 0 1 : ℂ) + Complex.I * (Real.sqrt A.det : ℂ)) := by
    have h' : (A 1 1 : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hc h11).ne'
    simp only [hlam, kswLam]; field_simp
  have hF10 : F1 0 = 0 := by
    simp only [hF1, hEdef, hN1, hN0, hcirc0, ksw_Ap_deriv_zero hdetpos]
    have : (A 0 1 : ℂ) * (2 * Real.pi * Complex.I) * 1 - lam * (A 1 1 : ℂ) = ((2 * Real.pi * Real.sqrt A.det : ℝ) : ℂ) := by
      rw [hlamA]; push_cast
      linear_combination (-(2 * (Real.pi : ℂ) * (Real.sqrt A.det : ℂ))) * Complex.I_mul_I
    simp only [one_mul, mul_one, sub_zero] at *
    simp
    push_cast at this ⊢
    linear_combination this
  have hEb : ∀ x, 0 ≤ x → x ≤ kswR1 c B → ‖E x‖ ≤ 3 := by
    intro x hx0 hx1
    simp only [hEdef, Complex.norm_exp]
    have h1 : (-lam * (x : ℂ)).re ≤ ‖lam‖ * x := by
      calc (-lam * (x : ℂ)).re ≤ ‖-lam * (x : ℂ)‖ := Complex.re_le_norm _
        _ = ‖lam‖ * x := by rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
    have h2 : ‖lam‖ * x ≤ 1 := by
      calc ‖lam‖ * x ≤ Λ * kswR1 c B := by gcongr
        _ ≤ 1 := by
          simp only [hΛ, kswR1]
          rw [show 4 * Real.pi * B / c * (c / (40 * (B + 1))) = (4 * Real.pi / 40) * (B / (B + 1)) by
            field_simp]
          have : B / (B + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have hp : Real.pi < 3.15 := Real.pi_lt_d2
          have : 0 ≤ B / (B + 1) := by positivity
          nlinarith
    calc Real.exp (-lam * (x : ℂ)).re ≤ Real.exp 1 := Real.exp_le_exp.2 (h1.trans h2)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hF2b : ∀ x ∈ Icc 0 (kswR1 c B), ‖F2 x‖ ≤ MF := by
    intro x hx
    have hEx := hEb x hx.1 hx.2
    have hN := ksw_norm_N_le hA x
    have hn1 : ‖N1 x‖ ≤ 2 * Real.pi * B := by
      simp only [hN1]
      rw [norm_mul, norm_mul, ksw_norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I]; simp [abs_of_pos hπ]
      rw [this]; nlinarith [hA.2.1 0 1]
    have hn2 : ‖N2 x‖ ≤ 4 * Real.pi ^ 2 * B := by
      simp only [hN2]
      rw [norm_mul, norm_mul, ksw_norm_circ, mul_one, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      have : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I]; simp [abs_of_pos hπ]
      rw [this]; nlinarith [hA.2.1 0 1, sq_nonneg Real.pi]
    have ha2 : ‖((deriv (deriv (kswAp A)) x : ℝ) : ℂ)‖ ≤ Ma := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := hMa A hA 2 (by norm_num) (by norm_num) x
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
    have hP : ‖N2 x - 2 * lam * N1 x + lam ^ 2 * kswN A x‖ ≤
        4 * Real.pi ^ 2 * B + 2 * Λ * (2 * Real.pi * B) + Λ ^ 2 * (3 * B) := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hn2 ?_)) ?_)
      · have h2 : ‖(2 : ℂ)‖ = 2 := by simp
        rw [norm_mul, norm_mul, h2]
        have := mul_le_mul hlamN hn1 (norm_nonneg _) hΛ0
        nlinarith
      · rw [norm_mul, norm_pow]
        have h0 := norm_nonneg lam
        have h0' := norm_nonneg (kswN A x)
        nlinarith [mul_le_mul hlamN hlamN h0 hΛ0]
    calc ‖F2 x‖ ≤ ‖(N2 x - 2 * lam * N1 x + lam ^ 2 * kswN A x) * E x‖ +
          ‖((deriv (deriv (kswAp A)) x : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ 3 * (4 * Real.pi ^ 2 * B + 2 * Λ * (2 * Real.pi * B) + Λ ^ 2 * (3 * B)) + Ma := by
          rw [norm_mul]
          have h0 := norm_nonneg (N2 x - 2 * lam * N1 x + lam ^ 2 * kswN A x)
          have hQ : 0 ≤ 4 * Real.pi ^ 2 * B + 2 * Λ * (2 * Real.pi * B) + Λ ^ 2 * (3 * B) := by positivity
          nlinarith [norm_nonneg (E x)]
  have hT := ksw_taylor2_c hFd hF1d hF0 hF10 hF2b r ⟨hr0, hr1⟩
  have ha : c / 2 ≤ kswAp A r := ksw_Ap_lower hc hA (by rw [abs_of_nonneg hr0]; exact hr1)
  have hapos : (0 : ℝ) < kswAp A r := lt_of_lt_of_le (by positivity) ha
  have hr1le : |r| ≤ 1 := by rw [abs_of_nonneg hr0]; linarith
  have hU := ksw_U_eq hs hdet hr1le
  rw [abs_of_nonneg hr0] at hU
  have hkey : kswU A (2 * Real.pi * r) * Complex.exp (-(kswLam A) * r) - 1 = F r / (kswAp A r : ℂ) := by
    rw [hU]
    have : (kswAp A r : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
    simp only [hF, hEdef, hlam]
    field_simp
  rw [hkey, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hapos, div_le_iff₀ hapos]
  have h2c : 0 ≤ MF * r ^ 2 := by positivity
  calc ‖F r‖ ≤ MF * r ^ 2 := hT
    _ ≤ 2 * MF / c * r ^ 2 * kswAp A r := by
        rw [show 2 * MF / c * r ^ 2 * kswAp A r = (MF * r ^ 2) * (2 * kswAp A r / c) by ring]
        have : 1 ≤ 2 * kswAp A r / c := by rw [le_div_iff₀ hc]; linarith
        nlinarith

theorem ksw_pow_sub_pow_le {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have : x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + (x - y) * y ^ k := by ring
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖y‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
    have h2 : ‖x‖ * ‖x ^ k - y ^ k‖ ≤ k * ‖x - y‖ := by
      calc _ ≤ 1 * ‖x ^ k - y ^ k‖ := by gcongr
        _ ≤ _ := by simpa using ih
    have h3 : ‖x - y‖ * ‖y‖ ^ k ≤ ‖x - y‖ := by
      calc _ ≤ ‖x - y‖ * 1 := by gcongr
        _ = _ := mul_one _
    push_cast; linarith

theorem ksw_norm_exp_sub_one_le {z : ℂ} (hz : z.re ≤ 0) : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  by_cases h : ‖z‖ ≤ 1
  · exact Complex.norm_exp_sub_one_le h
  · push_neg at h
    have h1 : ‖Complex.exp z‖ ≤ 1 := by
      rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 hz
    calc ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖z‖ := by simp; linarith

theorem ksw_term_abstract {lam u : ℂ} {M κ₀ Λ r t : ℝ} {n : ℕ} (hn : 0 < n) (hM0 : 0 ≤ M)
    (hκ₀0 : 0 < κ₀) (hΛ0 : 0 ≤ Λ) (ht : 0 ≤ t) (hr0 : 0 ≤ r) (hr40 : r ≤ 1)
    (hnr : (n : ℝ) * r = t) (hnr2 : (n : ℝ) * r ^ 2 = t ^ 2 / n)
    (hre : lam.re ≤ -κ₀) (hlamN : ‖lam‖ ≤ Λ) (hMr : M * r ≤ κ₀ / 2)
    (hε : ‖u * Complex.exp (-lam * r) - 1‖ ≤ M * r ^ 2) :
    ‖u ^ n‖ ≤ Real.exp (-(κ₀ / 2 * t)) ∧ ‖Complex.exp (lam * t)‖ ≤ Real.exp (-(κ₀ / 2 * t)) ∧
      ‖1 - u ^ n‖ ≤ (2 * Λ + M) * t ∧ ‖1 - Complex.exp (lam * t)‖ ≤ (2 * Λ + M) * t ∧
      ‖u ^ n - Complex.exp (lam * t)‖ ≤ (2 * Λ + M) * (t ^ 2 / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set y := Complex.exp (lam * r) with hy
  have hynorm : ‖y‖ ≤ Real.exp (-(κ₀ * r)) := by
    rw [hy, Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (lam * (r : ℂ)).re = lam.re * r := by simp
    rw [this]; have := mul_le_mul_of_nonneg_right hre hr0; linarith
  have hy1 : ‖y‖ ≤ 1 := hynorm.trans (Real.exp_le_one_iff.2 (by have := mul_nonneg hκ₀0.le hr0; linarith))
  set ε := u * Complex.exp (-lam * r) - 1 with hεdef
  have huy : u = y * (1 + ε) := by
    have : y * Complex.exp (-lam * r) = 1 := by
      rw [hy, ← Complex.exp_add]; simp
    calc u = u * (y * Complex.exp (-lam * r)) := by rw [this, mul_one]
      _ = y * (1 + ε) := by rw [hεdef]; ring
  have huy' : ‖u - y‖ ≤ M * r ^ 2 := by
    have : u - y = y * ε := by rw [huy]; ring
    rw [this, norm_mul]
    calc ‖y‖ * ‖ε‖ ≤ 1 * (M * r ^ 2) := by gcongr
      _ = _ := one_mul _
  have hun : ‖u‖ ≤ Real.exp (-(κ₀ / 2 * r)) := by
    rw [huy, norm_mul]
    have h1 : ‖1 + ε‖ ≤ Real.exp (M * r ^ 2) := by
      calc ‖1 + ε‖ ≤ ‖(1 : ℂ)‖ + ‖ε‖ := norm_add_le _ _
        _ ≤ 1 + M * r ^ 2 := by simp; exact hε
        _ ≤ _ := by linarith [Real.add_one_le_exp (M * r ^ 2)]
    calc ‖y‖ * ‖1 + ε‖ ≤ Real.exp (-(κ₀ * r)) * Real.exp (M * r ^ 2) := by
          gcongr
      _ = Real.exp (-(κ₀ * r) + M * r ^ 2) := (Real.exp_add _ _).symm
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          nlinarith [mul_nonneg hr0 hr0]
  have hu1 : ‖u‖ ≤ 1 := hun.trans (Real.exp_le_one_iff.2 (by have := mul_nonneg hκ₀0.le hr0; linarith))
  have hpow : y ^ n = Complex.exp (lam * t) := by
    rw [hy, ← Complex.exp_nat_mul, ← hnr]; congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_pow]
    calc ‖u‖ ^ n ≤ Real.exp (-(κ₀ / 2 * r)) ^ n := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; rw [← hnr]; ring
  · rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (lam * (t : ℂ)).re = lam.re * t := by simp
    rw [this]; have := mul_le_mul_of_nonneg_right hre ht; have := mul_nonneg hκ₀0.le ht; linarith
  · have h1 := ksw_pow_sub_pow_le (x := 1) (y := u) (by simp) hu1 n
    rw [one_pow] at h1
    have h2 : ‖1 - u‖ ≤ 2 * Λ * r + M * r ^ 2 := by
      have := ksw_norm_exp_sub_one_le (z := lam * r) (by
        have : (lam * (r : ℂ)).re = lam.re * r := by simp
        rw [this]; have := mul_le_mul_of_nonneg_right hre hr0; have := mul_nonneg hκ₀0.le hr0; linarith)
      have h3 : ‖1 - y‖ ≤ 2 * Λ * r := by
        rw [norm_sub_rev]
        refine this.trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
        have := mul_le_mul_of_nonneg_right hlamN hr0; linarith
      calc ‖1 - u‖ ≤ ‖1 - y‖ + ‖y - u‖ := by
            have := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) y u; exact this
        _ ≤ _ := by rw [norm_sub_rev y u]; linarith
    calc ‖1 - u ^ n‖ ≤ n * ‖1 - u‖ := h1
      _ ≤ n * (2 * Λ * r + M * r ^ 2) := by gcongr
      _ = 2 * Λ * t + M * r * t := by rw [← hnr]; ring
      _ ≤ (2 * Λ + M) * t := by
          have : M * r ≤ M := by nlinarith
          nlinarith
  · have := ksw_norm_exp_sub_one_le (z := lam * t) (by
      have : (lam * (t : ℂ)).re = lam.re * t := by simp
      rw [this]; have := mul_le_mul_of_nonneg_right hre ht; have := mul_nonneg hκ₀0.le ht; linarith)
    rw [norm_sub_rev]
    refine this.trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    have := mul_le_mul_of_nonneg_right hlamN ht
    have := mul_nonneg hM0 ht
    nlinarith
  · rw [← hpow]
    have := ksw_pow_sub_pow_le hu1 hy1 n
    calc ‖u ^ n - y ^ n‖ ≤ n * ‖u - y‖ := this
      _ ≤ n * (M * r ^ 2) := by gcongr
      _ = M * (t ^ 2 / n) := by rw [show (n : ℝ) * (M * r ^ 2) = M * (n * r ^ 2) by ring, hnr2]
      _ ≤ _ := by
          have : 0 ≤ t ^ 2 / n := by positivity
          nlinarith [this]


theorem ksw_term_bounds {c : ℝ} (B : ℝ) (hc : 0 < c) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ A ∈ kswPDSet c B, ∀ n : ℕ, 0 < n →
      ∀ t : ℝ, 0 ≤ t → t / n ≤ r₂ →
        ‖kswU A (2 * Real.pi * (t / n)) ^ n‖ ≤ Real.exp (-(κ * t)) ∧
        ‖Complex.exp (kswLam A * t)‖ ≤ Real.exp (-(κ * t)) ∧
        ‖1 - kswU A (2 * Real.pi * (t / n)) ^ n‖ ≤ C * t ∧
        ‖1 - Complex.exp (kswLam A * t)‖ ≤ C * t ∧
        ‖kswU A (2 * Real.pi * (t / n)) ^ n - Complex.exp (kswLam A * t)‖ ≤ C * (t ^ 2 / n) := by
  obtain ⟨M, hM0, hM⟩ := ksw_u_expand B hc
  have hπ := Real.pi_pos
  by_cases hBc : c ≤ B
  swap
  · refine ⟨1, one_pos, 0, le_rfl, 1, one_pos, fun A hA => ?_⟩
    exfalso; apply hBc
    exact (ksw_pd_diag hA).1.trans ((le_abs_self _).trans (hA.2.1 0 0))
  have hB0 : 0 < B := lt_of_lt_of_le hc hBc
  set κ₀ : ℝ := 2 * Real.pi * c / B with hκ₀
  have hκ₀0 : 0 < κ₀ := by positivity
  set Λ : ℝ := 4 * Real.pi * B / c with hΛ
  have hr1pos := ksw_kswR1_pos hc hB0.le
  refine ⟨κ₀ / 2, by positivity, 2 * Λ + M, by positivity,
    min (kswR1 c B) (κ₀ / (2 * (M + 1))), lt_min hr1pos (by positivity), ?_⟩
  intro A hA n hn t ht htn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set r : ℝ := t / n with hr
  have hr0 : 0 ≤ r := by positivity
  have hrr1 : r ≤ kswR1 c B := htn.trans (min_le_left _ _)
  have hrr2 : r ≤ κ₀ / (2 * (M + 1)) := htn.trans (min_le_right _ _)
  have hr40 : r ≤ 1 := hrr1.trans ((ksw_R1_le hc hA).trans (by norm_num))
  have hnr : (n : ℝ) * r = t := by rw [hr]; field_simp
  have hnr2 : (n : ℝ) * r ^ 2 = t ^ 2 / n := by
    rw [eq_div_iff hn0.ne']
    calc (n : ℝ) * r ^ 2 * n = ((n : ℝ) * r) ^ 2 := by ring
      _ = t ^ 2 := by rw [hnr]
  set lam := kswLam A with hlam
  have h11 := (ksw_pd_diag hA).2
  have h11B : A 1 1 ≤ B := (le_abs_self _).trans (hA.2.1 1 1)
  have hsqrt : c ≤ Real.sqrt A.det := Real.le_sqrt_of_sq_le (ksw_pd_det hc hA)
  have hre : lam.re ≤ -κ₀ := by
    rw [hlam, kswLam_re (lt_of_lt_of_le hc h11).ne']
    have : κ₀ ≤ 2 * Real.pi * Real.sqrt A.det / A 1 1 := by
      rw [hκ₀]
      exact div_le_div₀ (by positivity) (by nlinarith) (lt_of_lt_of_le hc h11) h11B
    linarith
  have hlamN : ‖lam‖ ≤ Λ := kswLam_norm_le hc hA
  have hMr : M * r ≤ κ₀ / 2 := by
    have : M * r ≤ M * (κ₀ / (2 * (M + 1))) := by gcongr
    calc _ ≤ _ := this
      _ ≤ κ₀ / 2 := by
        rw [show M * (κ₀ / (2 * (M + 1))) = κ₀ / 2 * (M / (M + 1)) by field_simp]
        have : M / (M + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        nlinarith
  have hε := hM A hA r hr0 hrr1
  have := ksw_term_abstract hn hM0 hκ₀0 (by positivity) ht hr0 hr40 hnr hnr2 hre hlamN hMr hε
  exact this

end

end TiltedIsing.KSWDraft
