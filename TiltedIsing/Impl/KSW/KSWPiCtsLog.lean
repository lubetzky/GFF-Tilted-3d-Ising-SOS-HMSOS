-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWPiCtsDeriv

/-! # KSW Lemma 6.4, part 2: `log kswAp` near `r = 0`

Uniform lower bound `kswAp A ≥ c/2` on `|r| ≤ r₁(c,B)`, value and derivative at `0`
(`a(0) = A₁₁`, `a'(0) = 2π √det A`), uniform fourth-derivative bound for `log ∘ kswAp A`
(from `ksw_log_fourth_deriv_quadratic` with `t = 1`) and the quadratic Taylor bound
`|F(x) − F(0) − F'(0) x| ≤ M₂ x²` for `x ∈ [0, r₁]`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix ContDiff

noncomputable section

/-- The radius `r₁ = c / (40 (B+1))` on which `kswAp A ≥ c/2`. -/
def kswR1 (c B : ℝ) : ℝ := c / (40 * (B + 1))

theorem ksw_Ap_zero (A : Hessian) : kswAp A 0 = A 1 1 := by
  simp [kswAp, kswGf, kswS2]

theorem ksw_Gg_zero (A : Hessian) : kswGg A 0 = Real.sqrt A.det := by
  simp [kswGg, kswSqB]

theorem ksw_deriv_cosform (p q κ : ℝ) :
    deriv (fun x => p + q * Real.cos (κ * x)) = fun x => (-(q * κ)) * Real.sin (κ * x) := by
  funext x
  have h1 : HasDerivAt (fun x => Real.cos (κ * x)) (-Real.sin (κ * x) * κ) x := by
    simpa using ((hasDerivAt_id x).const_mul κ).cos
  have := (h1.const_mul q).const_add p
  rw [this.deriv]; ring

theorem ksw_Ap_deriv_zero {A : Hessian} (hdet : 0 < A.det) :
    deriv (kswAp A) 0 = 2 * Real.pi * Real.sqrt A.det := by
  have hGf : kswGf A = fun x => (A 1 1 + (A 0 0 - A 0 1)) +
      (-(A 0 0 - A 0 1)) * Real.cos (2 * Real.pi * x) := by
    funext x; unfold kswGf; ring
  have hS : HasDerivAt kswS2 (2 * Real.pi) 0 := by
    have : HasDerivAt (fun x => 2 * Real.sin (Real.pi * x)) (2 * Real.pi) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul Real.pi).sin).const_mul 2
    exact this
  have hG : HasDerivAt (kswGf A) 0 0 := by
    have := (ksw_contDiff_Gf A).differentiable (by simp) 0
    have h := this.hasDerivAt
    rw [hGf, ksw_deriv_cosform] at h
    simpa [hGf] using h
  have hg : DifferentiableAt ℝ (kswGg A) 0 :=
    ((ksw_contDiff_Gg hdet).differentiable (by simp)) 0
  have := hG.add (hS.mul hg.hasDerivAt)
  rw [kswAp_eq, this.deriv]
  simp [kswS2, ksw_Gg_zero]

theorem ksw_Gg_le {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) (x : ℝ) :
    |kswGg A x| ≤ 3 * B := by
  have hdet : c ^ 2 ≤ A.det := ksw_pd_det hc hA
  have hAB := hA.2.1
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hAB 0 0)
  set D : ℝ := A 0 0 - A 0 1 with hD
  have hDb : |D| ≤ 2 * B := by
    have h1 := hAB 0 0
    have h2 := hAB 0 1
    calc |D| ≤ |A 0 0| + |A 0 1| := abs_sub _ _
      _ ≤ 2 * B := by linarith
  have hD2 : D ^ 2 ≤ 4 * B ^ 2 := by
    have := sq_le_sq' (by linarith [abs_le.mp hDb]) (abs_le.mp hDb).2
    nlinarith [this]
  have hb0 : 0 ≤ kswSqB A x := (by positivity : (0 : ℝ) ≤ c ^ 2).trans (hdet.trans ksw_sqB_ge)
  have hdetB : A.det ≤ B ^ 2 := ksw_pd_det_le hc hA
  have hbb : kswSqB A x ≤ 9 * B ^ 2 := by
    rw [ksw_sqB_eq]
    nlinarith [Real.sin_sq_le_one (Real.pi * x), sq_nonneg (Real.sin (Real.pi * x)),
      mul_le_mul_of_nonneg_left (Real.sin_sq_le_one (Real.pi * x)) (sq_nonneg D)]
  unfold kswGg
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (kswSqB A x) ≤ Real.sqrt ((3 * B) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
    _ = 3 * B := Real.sqrt_sq (by positivity)

theorem ksw_Ap_lower {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) {r : ℝ}
    (hr : |r| ≤ kswR1 c B) : c / 2 ≤ kswAp A r := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hA.2.1 0 0)
  have hG : c ≤ kswGf A r := (ksw_G_bounds hc hA (2 * Real.pi * r)).1
  have hg := ksw_Gg_le hc hA r
  have hs : |kswS2 r| ≤ 2 * Real.pi * |r| := by
    unfold kswS2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := Real.abs_sin_le_abs (x := Real.pi * r)
    rw [abs_mul, abs_of_pos Real.pi_pos] at this
    nlinarith
  have hprod : |kswS2 r * kswGg A r| ≤ 2 * Real.pi * |r| * (3 * B) := by
    rw [abs_mul]
    exact mul_le_mul hs hg (abs_nonneg _) (by positivity)
  have hr1 : 2 * Real.pi * |r| * (3 * B) ≤ c / 2 := by
    have h1 : |r| * (B + 1) ≤ c / 40 :=
      calc |r| * (B + 1) ≤ kswR1 c B * (B + 1) :=
            mul_le_mul_of_nonneg_right hr (by linarith)
        _ = c / 40 := by unfold kswR1; field_simp
    have h2 : |r| * B ≤ c / 40 := by nlinarith [abs_nonneg r]
    have hpi : Real.pi ≤ 3.15 := by linarith [Real.pi_lt_d2]
    have h3 := mul_le_mul hpi h2 (by positivity) (by norm_num)
    have e : 2 * Real.pi * |r| * (3 * B) = 6 * (Real.pi * (|r| * B)) := by ring
    rw [e]; linarith
  have : kswAp A r = kswGf A r + kswS2 r * kswGg A r := rfl
  rw [this]
  have := neg_abs_le (kswS2 r * kswGg A r)
  linarith

/-- Quadratic Taylor bound on `[0,R]` from first and second derivative data. -/
theorem ksw_taylor2 {F F1 F2 : ℝ → ℝ} {R M : ℝ}
    (hd1 : ∀ s ∈ Set.Icc 0 R, HasDerivAt F (F1 s) s)
    (hd2 : ∀ s ∈ Set.Icc 0 R, HasDerivAt F1 (F2 s) s) (hM : ∀ s ∈ Set.Icc 0 R, |F2 s| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc 0 R) : |F x - F 0 - F1 0 * x| ≤ M * x ^ 2 := by
  have hx0 := hx.1
  have step1 : ∀ s ∈ Set.Icc 0 R, |F1 s - F1 0| ≤ M * s := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := F1) (f' := F2) (a := 0) (b := s)
      (C := M) (fun y hy => (hd2 y ⟨hy.1, hy.2.trans hs.2⟩).hasDerivWithinAt)
      (fun y hy => by simpa using hM y ⟨hy.1, hy.2.le.trans hs.2⟩) s ⟨hs.1, le_rfl⟩
    simpa using this
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => F s - F1 0 * s)
    (f' := fun s => F1 s - F1 0) (a := 0) (b := x) (C := M * x)
    (fun y hy => by
      have h := (hd1 y ⟨hy.1, hy.2.trans hx.2⟩).sub ((hasDerivAt_id y).const_mul (F1 0))
      have h' : HasDerivAt (fun s => F s - F1 0 * s) (F1 y - F1 0 * 1) y := h
      simpa using h'.hasDerivWithinAt)
    (fun y hy => by
      have h1 := step1 y ⟨hy.1, hy.2.le.trans hx.2⟩
      have h2 : M * y ≤ M * x := by
        have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hx0.trans hx.2⟩)
        exact mul_le_mul_of_nonneg_left hy.2.le hM0
      simpa using h1.trans h2) x ⟨hx0, le_rfl⟩
  simp only [mul_zero, sub_zero, Real.norm_eq_abs] at this
  have e : F x - F1 0 * x - F 0 = F x - F 0 - F1 0 * x := by ring
  rw [e] at this
  calc |F x - F 0 - F1 0 * x| ≤ M * x * x := this
    _ = M * x ^ 2 := by ring

section FLog

variable {c B : ℝ}

theorem ksw_Ap_pos {A : Hessian} (hc : 0 < c) (hA : A ∈ kswPDSet c B) {r : ℝ}
    (hr : |r| ≤ kswR1 c B) : 0 < kswAp A r :=
  lt_of_lt_of_le (by positivity) (ksw_Ap_lower hc hA hr)

theorem ksw_det_pos (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) : 0 < A.det :=
  lt_of_lt_of_le (by positivity) (ksw_pd_det hc hA)

theorem ksw_kswR1_pos (hc : 0 < c) (hB : 0 ≤ B) : 0 < kswR1 c B := by
  unfold kswR1; positivity

/-- Uniform fourth-derivative bound for `log ∘ kswAp A` on `|y| ≤ r₁`. -/
theorem ksw_F_fourth (B : ℝ) (hc : 0 < c) :
    ∃ M4 : ℝ, 0 ≤ M4 ∧ ∀ A ∈ kswPDSet c B, ∀ y, |y| ≤ kswR1 c B →
      |iteratedDeriv 4 (fun x => Real.log (kswAp A x)) y| ≤ M4 := by
  obtain ⟨M, hM0, hM⟩ := ksw_Ap_bounds B hc
  refine ⟨6 * (M / (c / 2)) ^ 4 + 12 * (M / (c / 2)) ^ 3 + 7 * (M / (c / 2)) ^ 2 + M / (c / 2),
    by positivity, ?_⟩
  intro A hA y hy
  have hdet := ksw_det_pos hc hA
  have ha := ksw_contDiff_Ap hdet
  have hU : IsOpen {y | 0 < kswAp A y} := isOpen_lt continuous_const ha.continuous
  have := ksw_log_fourth_deriv_quadratic (t := 1) (c := c / 2) (B := M) ha hU (fun y hy => hy)
    (show y ∈ {y | 0 < kswAp A y} from ksw_Ap_pos hc hA hy) (by positivity) hM0 one_pos le_rfl
    (by simpa using ksw_Ap_lower hc hA hy) (by simpa using hM A hA 1 le_rfl (by norm_num) y)
    (fun j h2 h4 => hM A hA j (by omega) h4 y)
  simpa using this

/-- Second-derivative data and the quadratic Taylor bound for `F = log ∘ kswAp A`. -/
theorem ksw_F_taylor (B : ℝ) (hc : 0 < c) :
    ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ A ∈ kswPDSet c B, ∀ x ∈ Set.Icc 0 (kswR1 c B),
      |Real.log (kswAp A x) - Real.log (A 1 1) -
        (2 * Real.pi * Real.sqrt A.det / A 1 1) * x| ≤ M2 * x ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := ksw_Ap_bounds B hc
  refine ⟨M / (c / 2) + (M / (c / 2)) ^ 2, by positivity, ?_⟩
  intro A hA x hx
  have hdet := ksw_det_pos hc hA
  have ha := ksw_contDiff_Ap hdet
  set a := kswAp A with hadef
  have hpos : ∀ y, |y| ≤ kswR1 c B → 0 < a y := fun y hy => ksw_Ap_pos hc hA hy
  have hr : ∀ s ∈ Set.Icc (0 : ℝ) (kswR1 c B), |s| ≤ kswR1 c B := fun s hs => by
    rw [abs_of_nonneg hs.1]; exact hs.2
  have hLb : ∀ y, |y| ≤ kswR1 c B →
      |kswL a 1 y| ≤ M / (c / 2) ∧ |kswL a 2 y| ≤ M / (c / 2) := by
    intro y hy
    have := ksw_L_bounds (a := a) (y := y) (t := 1) (c := c / 2) (B := M) (by positivity)
      one_pos (by simpa using ksw_Ap_lower hc hA hy) (by simpa using hM A hA 1 le_rfl (by norm_num) y)
      (fun j h2 h4 => hM A hA j (by omega) h4 y)
    refine ⟨by simpa using this.1, by simpa using this.2 2 le_rfl (by norm_num)⟩
  have hd1 : ∀ s ∈ Set.Icc (0 : ℝ) (kswR1 c B),
      HasDerivAt (fun x => Real.log (a x)) (kswL a 1 s) s := by
    intro s hs
    have h0 : HasDerivAt a (iteratedDeriv 1 a s) s := by
      simpa using ksw_hasDerivAt_iter ha 0 s
    exact h0.log (hpos s (hr s hs)).ne'
  have hd2 : ∀ s ∈ Set.Icc (0 : ℝ) (kswR1 c B), HasDerivAt (kswL a 1)
      (kswL a 2 s - kswL a 1 s * kswL a 1 s) s :=
    fun s hs => ksw_hasDerivAt_L ha 1 (hpos s (hr s hs)).ne'
  have hT := ksw_taylor2 (F := fun x => Real.log (a x)) (F1 := kswL a 1)
    (F2 := fun s => kswL a 2 s - kswL a 1 s * kswL a 1 s) (R := kswR1 c B)
    (M := M / (c / 2) + (M / (c / 2)) ^ 2) hd1 hd2
    (fun s hs => by
      obtain ⟨h1, h2⟩ := hLb s (hr s hs)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have : |kswL a 1 s| * |kswL a 1 s| ≤ (M / (c / 2)) ^ 2 := by
        rw [sq]; exact mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
      linarith) hx
  have hL10 : kswL a 1 0 = 2 * Real.pi * Real.sqrt A.det / A 1 1 := by
    unfold kswL
    rw [iteratedDeriv_one, hadef, ksw_Ap_deriv_zero hdet, ksw_Ap_zero]
  have hA0 : a 0 = A 1 1 := ksw_Ap_zero A
  rw [hL10, hA0] at hT
  exact hT

end FLog
end

end TiltedIsing.KSWDraft

