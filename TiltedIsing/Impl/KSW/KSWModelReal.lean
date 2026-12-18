-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWModelSymbol

/-! # KSW model symbol: real form

On the torus `P̃(e^{iθ},e^{iφ}) = 4[A₀₀ s_θ² + A₁₁ s_φ² + 2 A₀₁ cos((θ+φ)/2) s_θ s_φ]`,
`s_x = sin(x/2)`, with the uniform lower bound `P̃ ≥ 4 det A/(A₀₀+A₁₁) (s_θ² + s_φ²)` and no use
of `β`; closure of `kswPDSet` under positive scaling. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Complex
open scoped Classical Matrix

noncomputable section

/-- Real form of the model symbol on the torus. -/
def kswRealForm (A : Hessian) (θ φ : ℝ) : ℝ :=
  4 * (A 0 0 * Real.sin (θ / 2) ^ 2 + A 1 1 * Real.sin (φ / 2) ^ 2 +
    2 * A 0 1 * Real.cos ((θ + φ) / 2) * Real.sin (θ / 2) * Real.sin (φ / 2))

theorem ksw_circ_cs (x : ℝ) : kswCirc x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  rw [kswCirc, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem ksw_symbol_real (A : Hessian) (θ φ : ℝ) :
    kswModelSymbol A (kswCirc θ) (kswCirc φ) = (kswRealForm A θ φ : ℂ) := by
  have hzi : (kswCirc θ)⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    rw [ksw_circ_inv, ksw_circ_cs]; simp [Real.cos_neg, Real.sin_neg]; ring
  have hwi : (kswCirc φ)⁻¹ = (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [ksw_circ_inv, ksw_circ_cs]; simp [Real.cos_neg, Real.sin_neg]; ring
  unfold kswModelSymbol
  rw [div_eq_mul_inv (kswBeta A (kswCirc θ)⁻¹) (kswCirc φ), hwi]
  unfold kswBeta kswGamma
  rw [hzi, ksw_circ_cs θ, ksw_circ_cs φ]
  unfold kswRealForm
  obtain ⟨a, rfl⟩ : ∃ a, θ = 2 * a := ⟨θ / 2, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, φ = 2 * b := ⟨φ / 2, by ring⟩
  have e1 : 2 * a / 2 = a := by ring
  have e2 : 2 * b / 2 = b := by ring
  have e3 : (2 * a + 2 * b) / 2 = a + b := by ring
  rw [e1, e2, e3]
  have hca : Real.cos a ^ 2 = 1 - Real.sin a ^ 2 := by linarith [Real.sin_sq_add_cos_sq a]
  have hcb : Real.cos b ^ 2 = 1 - Real.sin b ^ 2 := by linarith [Real.sin_sq_add_cos_sq b]
  simp only [Real.cos_two_mul, Real.sin_two_mul, Real.cos_add]
  generalize Real.cos a = ca at *
  generalize Real.sin a = sa at *
  generalize Real.cos b = cb at *
  generalize Real.sin b = sb at *
  have hca' : (ca : ℂ) ^ 2 = 1 - (sa : ℂ) ^ 2 := by exact_mod_cast hca
  have hcb' : (cb : ℂ) ^ 2 = 1 - (sb : ℂ) ^ 2 := by exact_mod_cast hcb
  push_cast
  ring_nf
  simp only [Complex.I_sq, hca', hcb']
  ring_nf

/-- Uniform lower bound for the real form, without `β`. -/
theorem ksw_realForm_lower {A : Hessian} (h0 : 0 < A 0 0) (h1 : 0 < A 1 1)
    (hd : 0 ≤ A 0 0 * A 1 1 - A 0 1 ^ 2) (θ φ : ℝ) :
    4 * ((A 0 0 * A 1 1 - A 0 1 ^ 2) / (A 0 0 + A 1 1)) *
        (Real.sin (θ / 2) ^ 2 + Real.sin (φ / 2) ^ 2) ≤ kswRealForm A θ φ := by
  unfold kswRealForm
  set x := Real.sin (θ / 2)
  set y := Real.sin (φ / 2)
  set κ := Real.cos ((θ + φ) / 2) with hκ
  have hκ2 : κ ^ 2 ≤ 1 := by
    have := Real.sin_sq_add_cos_sq ((θ + φ) / 2)
    nlinarith [sq_nonneg (Real.sin ((θ + φ) / 2))]
  have hs : 0 < A 0 0 + A 1 1 := by positivity
  have key : (A 0 0 * A 1 1 - A 0 1 ^ 2) * (x ^ 2 + y ^ 2) ≤
      (A 0 0 + A 1 1) * (A 0 0 * x ^ 2 + A 1 1 * y ^ 2 + 2 * A 0 1 * κ * x * y) := by
    have e1 := sq_nonneg (A 0 0 * x + κ * A 0 1 * y)
    have e2 := sq_nonneg (κ * A 0 1 * x + A 1 1 * y)
    have e3 : 0 ≤ (1 - κ ^ 2) * A 0 1 ^ 2 * (x ^ 2 + y ^ 2) := by
      have : 0 ≤ 1 - κ ^ 2 := by linarith
      positivity
    nlinarith [e1, e2, e3]
  have e : 4 * ((A 0 0 * A 1 1 - A 0 1 ^ 2) / (A 0 0 + A 1 1)) * (x ^ 2 + y ^ 2) =
      4 * ((A 0 0 * A 1 1 - A 0 1 ^ 2) * (x ^ 2 + y ^ 2)) / (A 0 0 + A 1 1) := by
    field_simp
  rw [e, div_le_iff₀ hs]
  nlinarith [key]

theorem ksw_norm_symbol_lower {A : Hessian} (hs : A 0 1 = A 1 0) (h0 : 0 < A 0 0)
    (h1 : 0 < A 1 1) (hd : 0 ≤ A.det) (θ φ : ℝ) :
    4 * (A.det / (A 0 0 + A 1 1)) * (Real.sin (θ / 2) ^ 2 + Real.sin (φ / 2) ^ 2) ≤
      ‖kswModelSymbol A (kswCirc θ) (kswCirc φ)‖ := by
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, ← hs]; ring
  rw [hdet] at hd ⊢
  have := ksw_realForm_lower h0 h1 hd θ φ
  have hnn : 0 ≤ kswRealForm A θ φ := le_trans (by positivity) this
  rw [ksw_symbol_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact this

/-- `kswPDSet` is closed under positive scaling. -/
theorem ksw_kswPDSet_smul {c B r : ℝ} (hr : 0 < r) {A : Hessian} (hA : A ∈ kswPDSet c B) :
    r • A ∈ kswPDSet (r * c) (r * B) := by
  obtain ⟨hs, hb, hq⟩ := hA
  refine ⟨by simp [hs], fun i j => ?_, fun x => ?_⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
    gcongr
    exact hb i j
  · simp only [Matrix.smul_apply, smul_eq_mul]
    have := mul_le_mul_of_nonneg_left (hq x) hr.le
    nlinarith [this]

end

end TiltedIsing.KSWDraft
