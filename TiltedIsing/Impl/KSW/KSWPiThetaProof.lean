-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWThetaTail
public import TiltedIsing.Impl.KSW.KSWThetaArith
public import TiltedIsing.Impl.KSW.KSWPiThetaStatement

/-! # KSW Lemma 6.5: proof of `KSWPiThetaStatement` -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set
open scoped Classical Matrix

noncomputable section

theorem ksw_theta_int (z τ : ℂ) (j : ℤ) : jacobiTheta₂ (z + j) τ = jacobiTheta₂ z τ := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [show z + ((i + 1 : ℤ) : ℂ) = (z + ((i : ℤ) : ℂ)) + 1 by push_cast; ring, jacobiTheta₂_add_left]
    simpa using ih
  | pred i ih =>
    have := jacobiTheta₂_add_left (z + ((-i - 1 : ℤ) : ℂ)) τ
    rw [show z + ((-i - 1 : ℤ) : ℂ) + 1 = z + ((-i : ℤ) : ℂ) by push_cast; ring] at this
    rw [← this, ih]

theorem ksw_rpow_T {n : ℕ} (hn : 0 < n) :
    (((n : ℝ) ^ ((1 : ℝ) / 5)) ^ 5 = n) ∧
    ((n : ℝ) ^ ((2 : ℝ) / 5) = ((n : ℝ) ^ ((1 : ℝ) / 5)) ^ 2) ∧
    ((n : ℝ) ^ (-((4 : ℝ) / 5)) = (n : ℝ) ^ ((1 : ℝ) / 5) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  · rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn0.le]; norm_num
  · rw [show -((4 : ℝ) / 5) = (1 : ℝ) / 5 + (-1) by norm_num, Real.rpow_add hn0, Real.rpow_neg_one]
    ring

theorem ksw_model_bounds {κτ T φ₀ E : ℝ} {τ : ℂ} {ψ : ℝ} (hκτ0 : 0 < κτ) (hφ₀pos : 0 < φ₀)
    (hφ₀le : φ₀ ≤ 1)
    (hdec : ∀ t : ℝ, 0 ≤ t → ‖Complex.exp (2 * Real.pi * Complex.I * τ * (t : ℂ))‖ ≤ Real.exp (-(κτ * t)))
    (hE : E = Real.exp (-(κτ * (T - 1)))) (hE12 : E ≤ 1 / 2) :
    (∀ m : ℤ, T - 1 ≤ |φ₀ + m| → |φ₀ + m| ≤ T + 1 →
      |kswTwoSided (kswModA τ ψ φ₀) (kswModB τ ψ φ₀) m| ≤ 4 * E) ∧
    (∀ K : ℕ, T - 1 ≤ K → |∑' j, kswModA τ ψ φ₀ (K + j)| ≤ 4 * E / (1 - Real.exp (-κτ))) ∧
    (∀ K : ℕ, T - 1 ≤ K → |∑' j, kswModB τ ψ φ₀ (K + j)| ≤ 4 * E / (1 - Real.exp (-κτ))) := by
  set q : ℝ := Real.exp (-κτ) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  set a := kswModA τ ψ φ₀ with ha
  set b := kswModB τ ψ φ₀ with hb
  have hAt : ∀ j : ℕ, Real.exp (-(κτ * (φ₀ + j))) ≤ 1 / 2 → |a j| ≤ 4 * Real.exp (-(κτ * (φ₀ + j))) := by
    intro j hj
    have hz := hdec (φ₀ + j) (by positivity)
    have hn1 : ‖Complex.exp (-(2 * Real.pi * Complex.I * ψ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
    have := ksw_abs_log_one_sub_le (z := Complex.exp (-(2 * Real.pi * Complex.I * ψ)) *
      Complex.exp (2 * Real.pi * Complex.I * τ * ((φ₀ + j : ℝ) : ℂ)))
      (by rw [norm_mul, hn1, one_mul]; exact hz.trans hj)
    rw [norm_mul, hn1, one_mul] at this
    exact this.trans (by linarith)
  have hBt : ∀ j : ℕ, Real.exp (-(κτ * (j + 1 - φ₀))) ≤ 1 / 2 → |b j| ≤ 4 * Real.exp (-(κτ * (j + 1 - φ₀))) := by
    intro j hj
    have hz := hdec (j + 1 - φ₀) (by linarith)
    have hn1 : ‖Complex.exp (2 * Real.pi * Complex.I * ψ)‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
    have := ksw_abs_log_one_sub_le (z := Complex.exp (2 * Real.pi * Complex.I * ψ) *
      Complex.exp (2 * Real.pi * Complex.I * τ * ((j + 1 - φ₀ : ℝ) : ℂ)))
      (by rw [norm_mul, hn1, one_mul]; exact hz.trans hj)
    rw [norm_mul, hn1, one_mul] at this
    exact this.trans (by linarith)
  have hqe : ∀ K : ℕ, T - 1 ≤ K → q ^ K ≤ E := by
    intro K hK
    rw [hq, ← Real.exp_nat_mul, hE]
    apply Real.exp_le_exp.2
    nlinarith [mul_le_mul_of_nonneg_left hK hκτ0.le]
  have H2 : ∀ m : ℤ, T - 1 ≤ |φ₀ + m| → |φ₀ + m| ≤ T + 1 → |kswTwoSided a b m| ≤ 4 * E := by
    intro m h1 h2
    by_cases hm0 : 0 ≤ m
    · have hc' : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0
      have hm0' : (0 : ℝ) ≤ m := by exact_mod_cast hm0
      rw [abs_of_nonneg (by linarith)] at h1
      have hex : Real.exp (-(κτ * (φ₀ + (m.toNat : ℕ)))) ≤ E := by
        rw [hc', hE]; apply Real.exp_le_exp.2; nlinarith [mul_le_mul_of_nonneg_left h1 hκτ0.le]
      have := hAt m.toNat (hex.trans hE12)
      simp only [kswTwoSided, if_pos hm0]
      linarith
    · have hm0' : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      have hc' : (((-m - 1).toNat : ℕ) : ℝ) = -(m : ℝ) - 1 := by
        have h2 : (((-m - 1).toNat : ℕ) : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
        have h3 := congrArg (Int.cast (R := ℝ)) h2
        push_cast at h3; linarith
      rw [abs_of_nonpos (by linarith)] at h1
      have hex : Real.exp (-(κτ * (((-m - 1).toNat : ℕ) + 1 - φ₀))) ≤ E := by
        rw [hc', hE]; apply Real.exp_le_exp.2
        nlinarith [mul_le_mul_of_nonneg_left (show T - 1 ≤ -(φ₀ + m) by linarith) hκτ0.le]
      have := hBt (-m - 1).toNat (hex.trans hE12)
      simp only [kswTwoSided, if_neg hm0]
      linarith
  have H3a : ∀ K : ℕ, T - 1 ≤ K → |∑' j, a (K + j)| ≤ 4 * E / (1 - q) := by
    intro K hK
    have hKE := hqe K hK
    have hf : ∀ j, |a (K + j)| ≤ 4 * q ^ (K + j) := by
      intro j
      have hqj : q ^ (K + j) = Real.exp (-(κτ * ((K + j : ℕ) : ℝ))) := by
        rw [hq, ← Real.exp_nat_mul]; congr 1; ring
      have hle : Real.exp (-(κτ * (φ₀ + ((K + j : ℕ) : ℝ)))) ≤ q ^ (K + j) := by
        rw [hqj]; apply Real.exp_le_exp.2; nlinarith
      have hqK : q ^ (K + j) ≤ q ^ K := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      have := hAt (K + j) (hle.trans (hqK.trans (hKE.trans hE12)))
      linarith
    refine (ksw_tail_bound hq0 hq1 K hf).trans ?_
    gcongr
  have H3b : ∀ K : ℕ, T - 1 ≤ K → |∑' j, b (K + j)| ≤ 4 * E / (1 - q) := by
    intro K hK
    have hKE := hqe K hK
    have hf : ∀ j, |b (K + j)| ≤ 4 * q ^ (K + j) := by
      intro j
      have hqj : q ^ (K + j) = Real.exp (-(κτ * ((K + j : ℕ) : ℝ))) := by
        rw [hq, ← Real.exp_nat_mul]; congr 1; ring
      have hle : Real.exp (-(κτ * (((K + j : ℕ) : ℝ) + 1 - φ₀))) ≤ q ^ (K + j) := by
        rw [hqj]; apply Real.exp_le_exp.2; nlinarith
      have hqK : q ^ (K + j) ≤ q ^ K := pow_le_pow_of_le_one hq0.le hq1.le (by omega)
      have := hBt (K + j) (hle.trans (hqK.trans (hKE.trans hE12)))
      linarith
    refine (ksw_tail_bound hq0 hq1 K hf).trans ?_
    gcongr
  exact ⟨H2, H3a, H3b⟩

theorem ksw_pi_theta : KSWPiThetaStatement := by
  intro c B hc
  by_cases hBc : c ≤ B
  swap
  · refine ⟨0, le_rfl, 0, fun A hA => ?_⟩
    exfalso; apply hBc
    exact (ksw_pd_diag hA).1.trans ((le_abs_self _).trans (hA.2.1 0 0))
  have hB0 : 0 < B := lt_of_lt_of_le hc hBc
  obtain ⟨κg, hκg, Kg, hKg, r₃, hr₃, HG⟩ := ksw_g_point B hc
  set κτ : ℝ := 2 * Real.pi * c / B with hκτ
  have hκτ0 : 0 < κτ := by positivity
  set q : ℝ := Real.exp (-κτ) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1q : 0 < 1 - q := by linarith
  set T₀ : ℝ := 2 + Real.log 2 / κτ + 2 / r₃ with hT₀
  have hlog2 : 0 ≤ Real.log 2 / κτ := div_nonneg (Real.log_nonneg (by norm_num)) hκτ0.le
  have h2r : 0 ≤ 2 / r₃ := by positivity
  have hT₀1 : 2 ≤ T₀ := by linarith
  refine ⟨20 * Kg + 3 * (8 / 3 + 8 / (1 - q)) * (2 * Real.exp κτ / κτ ^ 2),
    add_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (by norm_num) (div_nonneg (by norm_num) h1q.le))) (by positivity)),
    ⌈T₀ ^ 5⌉₊ + 1, ?_⟩
  intro A hA n hn φ ψ φm ψm hφm1 hφm2 hψm1 hψm2 ⟨k, hk⟩ ⟨l, hl⟩ R S hspec hd
  have hn' : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  obtain ⟨hT5, hn25, hmu⟩ := ksw_rpow_T hn'
  set T : ℝ := (n : ℝ) ^ ((1 : ℝ) / 5) with hT
  have hT0 : 0 < T := by positivity
  have hnT : (n : ℝ) = T ^ 5 := hT5.symm
  have hTT₀ : T₀ ≤ T := by
    by_contra hlt; push_neg at hlt
    have h1 : T ^ 5 < T₀ ^ 5 := pow_lt_pow_left₀ hlt hT0.le (by norm_num)
    have h2 : T₀ ^ 5 ≤ (n : ℝ) := by
      have : ((⌈T₀ ^ 5⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this
      have := Nat.le_ceil (T₀ ^ 5)
      linarith
    linarith
  have hT1 : 2 ≤ T := hT₀1.trans hTT₀
  set ρ : ℝ := kswDist φ ψ with hρ
  have hρ3 : ρ ≤ 3 := ksw_dist_le_three φ ψ
  set E : ℝ := Real.exp (-(κτ * (T - 1))) with hE
  have hE12 : E ≤ 1 / 2 := by
    have h1 : Real.log 2 ≤ κτ * (T - 1) := by
      have : Real.log 2 / κτ ≤ T - 1 := by linarith
      rwa [div_le_iff₀ hκτ0, mul_comm] at this
    calc E ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.2 (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hrT : (T + 1) / n ≤ r₃ := by
    have h2r' : 2 / r₃ ≤ T := by linarith
    have : 2 ≤ r₃ * T := by rw [div_le_iff₀ hr₃] at h2r'; linarith
    rw [div_le_iff₀ hn0, hnT]
    have hT5' : T ^ 2 ≤ T ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [mul_pos hr₃ hT0]
  have hρpos : 0 < ρ := hd
  -- phases
  set φ₀ : ℝ := φm + 1 / 2 with hφ₀
  have hφ₀pos : 0 < φ₀ := by rw [hφ₀]; linarith
  have hφ₀le : φ₀ ≤ 1 := by rw [hφ₀]; linarith
  have hφd : φ₀ = φ + ((k + 1 : ℤ) : ℝ) := by rw [hφ₀, hk]; push_cast; ring
  obtain ⟨hτ, hBpos⟩ := ksw_tau_im_lower hc hA
  set τ : ℂ := shape A with hτdef
  have hτpos : 0 < τ.im := lt_of_lt_of_le (by positivity) hτ
  have hne : ¬ (φ₀ = 1 ∧ Complex.exp (2 * Real.pi * Complex.I * ψ) = 1) := by
    rintro ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h2
    have hψj : ψ = j := by
      have h3 : (ψ : ℂ) = j := by
        have : (2 * Real.pi * Complex.I) * (ψ : ℂ) = (2 * Real.pi * Complex.I) * j := by
          rw [hj]; ring
        exact mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) this
      exact_mod_cast h3
    exact ksw_dist_ne_zero hd (-k) j ⟨by rw [hφd] at h1; push_cast at h1 ⊢; linarith, hψj⟩
  obtain ⟨hsa, hsb, hsum, hθ0, hG0⟩ := ksw_model_sum hτpos hφ₀pos hφ₀le hne
  set a := kswModA τ ψ φ₀ with ha
  set b := kswModB τ ψ φ₀ with hb
  have hdec : ∀ t : ℝ, 0 ≤ t → ‖Complex.exp (2 * Real.pi * Complex.I * τ * (t : ℂ))‖ ≤ Real.exp (-(κτ * t)) := by
    intro t ht
    rw [ksw_norm_exp_tau]
    apply Real.exp_le_exp.2
    have : κτ * t ≤ 2 * Real.pi * τ.im * t := by
      rw [hκτ]
      have h2 : 2 * Real.pi * (c / B) ≤ 2 * Real.pi * τ.im := by gcongr
      have h3 : 2 * Real.pi * c / B = 2 * Real.pi * (c / B) := by ring
      rw [h3]; nlinarith
    linarith
  obtain ⟨H2, H3a, H3b⟩ := ksw_model_bounds (τ := τ) (ψ := ψ) hκτ0 hφ₀pos hφ₀le hdec hE hE12
  set e₀ : ℝ := Kg * ((T + 1) ^ 2 / n) / ρ with he₀
  have H1 : ∀ m : ℤ, |φ₀ + m| ≤ T + 1 →
      |((fun r => (∑ s ∈ S, kswPrect A r s) - n * kswIntPrect A r) ((φ₀ + m) / n)) -
        kswTwoSided a b m| ≤ e₀ := by
    intro m hm
    have hmr : |φ₀ + m| / n ≤ r₃ := (div_le_div_of_nonneg_right hm hn0.le).trans hrT
    obtain ⟨-, hgb⟩ := HG A hA n hn' φ ψ φ₀ (k + 1) hφd hφ₀pos hφ₀le S hspec.2 hd m hmr
    refine hgb.trans ?_
    rw [he₀]
    gcongr
  have hR : ∀ r, r ∈ R ↔ (∃ m : ℤ, r = (φ₀ + m) / n) ∧ |r| ≤ T / n := by
    intro r
    rw [hspec.1 r, hmu]
    constructor
    · rintro ⟨⟨i, hi⟩, hr⟩
      refine ⟨⟨i - (k + 1), ?_⟩, hr⟩
      rw [hi, hφd]; push_cast; field_simp; ring
    · rintro ⟨⟨m, hm⟩, hr⟩
      refine ⟨⟨m + (k + 1), ?_⟩, hr⟩
      rw [hm, hφd]; push_cast; field_simp; ring
  have hmain := ksw_lattice hn' (T := T) (e₀ := e₀) (ε₁ := 4 * E) (ε₂ := 4 * E / (1 - q))
    (by linarith) hφ₀pos hφ₀le hsa hsb (g := fun r => (∑ s ∈ S, kswPrect A r s) - n * kswIntPrect A r)
    H1 H2 H3a H3b hR
  have hargs : (φm : ℂ) * τ - (ψm : ℂ) =
      (((φ₀ : ℂ) - 1 / 2) * τ - ψ + 1 / 2) + (((-1 - l : ℤ)) : ℂ) := by
    rw [hφ₀, hl]; push_cast; ring
  have hθeq : jacobiTheta₂ ((φm : ℂ) * τ - (ψm : ℂ)) τ =
      jacobiTheta₂ (((φ₀ : ℂ) - 1 / 2) * τ - ψ + 1 / 2) τ := by
    rw [hargs, ksw_theta_int]
  have hlogsum : ∑' j, a j + ∑' j, b j =
      2 * Real.log (‖jacobiTheta₂ ((φm : ℂ) * τ - (ψm : ℂ)) τ‖ /
        ‖∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) * τ))‖) := by
    rw [← hsa.tsum_add hsb, hsum, hθeq, Real.log_div (norm_ne_zero_iff.2 hθ0) (norm_ne_zero_iff.2 hG0)]
  have hfin := ksw_final_arith (Kg := Kg) (κ := κτ) (T := T) (ρ := ρ) hKg hκτ0 (by linarith) hρpos hρ3
  have hn25' : (n : ℝ) ^ ((2 : ℝ) / 5) = T ^ 2 := hn25
  rw [hn25']
  have hmain' : |kswPiTheta n A R S - 2 * Real.log (‖jacobiTheta₂ ((φm : ℂ) * τ - (ψm : ℂ)) τ‖ /
        ‖∏' j : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) + 1) * τ))‖)| ≤
      (2 * T + 2) * e₀ + 2 / 3 * (e₀ + 4 * E) + 2 * (4 * E / (1 - q)) := by
    rw [← hlogsum]; exact hmain
  refine hmain'.trans ?_
  rw [he₀, hnT]
  exact hfin

end

end TiltedIsing.KSWDraft

