-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWWellShapedExtra

/-! # KSW model symbol

The model symbol `P̃(z,w) = β(z) w + β(1/z)/w − 2γ(z)` of KSW (Eq. (61)) attached to a
Hessian `A` (entries `A₀₀ = A*`, `A₀₁ = B*`, `A₁₁ = Ã`), its roots `w_±` (Eq. (62)) on the unit
circle `z = e^{iθ}`, and the root expansion (Eq. (63)), uniform over `A ∈ kswPDSet c B`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Complex
open scoped Classical Matrix

noncomputable section

/-- `β(z) = −Ã + B*(1−z)`. -/
def kswBeta (A : Hessian) (z : ℂ) : ℂ := -(A 1 1 : ℂ) + (A 0 1 : ℂ) * (1 - z)

/-- `γ(z) = (A*−B*) (z+1/z)/2 − (A*+Ã−B*)`. -/
def kswGamma (A : Hessian) (z : ℂ) : ℂ :=
  ((A 0 0 - A 0 1 : ℝ) : ℂ) * ((z + z⁻¹) / 2) - ((A 0 0 + A 1 1 - A 0 1 : ℝ) : ℂ)

/-- The model symbol `P̃(z,w)`. -/
def kswModelSymbol (A : Hessian) (z w : ℂ) : ℂ :=
  kswBeta A z * w + kswBeta A z⁻¹ / w - 2 * kswGamma A z

/-- The unit-circle point `e^{iθ}`. -/
def kswCirc (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

/-- `−γ(e^{iθ})`, a real number. -/
def kswG (A : Hessian) (θ : ℝ) : ℝ := A 1 1 + (A 0 0 - A 0 1) * (1 - Real.cos θ)

/-- `δ(z) = √(γ(z)² − β(z) β(1/z))` at `z = e^{iθ}`. -/
def kswDelta (A : Hessian) (θ : ℝ) : ℝ :=
  Real.sqrt (kswG A θ ^ 2 - ‖kswBeta A (kswCirc θ)‖ ^ 2)

/-- `w₊(z) = β(z)⁻¹ (γ(z) − δ(z))`. -/
def kswRootPlus (A : Hessian) (θ : ℝ) : ℂ :=
  (kswGamma A (kswCirc θ) - (kswDelta A θ : ℂ)) / kswBeta A (kswCirc θ)

/-- `w₋(z) = β(z)⁻¹ (γ(z) + δ(z))`. -/
def kswRootMinus (A : Hessian) (θ : ℝ) : ℂ :=
  (kswGamma A (kswCirc θ) + (kswDelta A θ : ℂ)) / kswBeta A (kswCirc θ)

theorem ksw_circ_inv (θ : ℝ) : (kswCirc θ)⁻¹ = kswCirc (-θ) := by
  simp [kswCirc, ← Complex.exp_neg]

theorem ksw_gamma_circ (A : Hessian) (θ : ℝ) : kswGamma A (kswCirc θ) = -(kswG A θ : ℂ) := by
  have h : kswCirc θ + (kswCirc θ)⁻¹ = 2 * (Real.cos θ : ℂ) := by
    rw [ksw_circ_inv]
    simp only [kswCirc]
    rw [Complex.ofReal_cos, Complex.two_cos]
    push_cast; simp [neg_mul]
  rw [kswGamma, h, kswG]; push_cast; ring

theorem ksw_beta_circ (A : Hessian) (θ : ℝ) :
    kswBeta A (kswCirc θ) =
      ((-(A 1 1) + A 0 1 * (1 - Real.cos θ) : ℝ) : ℂ) + ((-(A 0 1 * Real.sin θ) : ℝ) : ℂ) * Complex.I := by
  rw [kswBeta, kswCirc, Complex.exp_mul_I]
  push_cast
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring

theorem ksw_beta_inv_circ (A : Hessian) (θ : ℝ) :
    kswBeta A (kswCirc θ)⁻¹ = (starRingEnd ℂ) (kswBeta A (kswCirc θ)) := by
  rw [ksw_circ_inv, ksw_beta_circ, ksw_beta_circ]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

theorem ksw_norm_beta_sq (A : Hessian) (θ : ℝ) :
    ‖kswBeta A (kswCirc θ)‖ ^ 2 =
      (A 1 1 - A 0 1 * (1 - Real.cos θ)) ^ 2 + (A 0 1 * Real.sin θ) ^ 2 := by
  rw [ksw_beta_circ, Complex.sq_norm, Complex.normSq_add_mul_I]
  ring

/-- Closed form of the discriminant: `γ² − |β|² = u (2 det A + (A*−B*)² u)`, `u = 1 − cos θ`. -/
theorem ksw_disc_closed {A : Hessian} (hs : A 0 1 = A 1 0) (θ : ℝ) :
    kswG A θ ^ 2 - ‖kswBeta A (kswCirc θ)‖ ^ 2 =
      (1 - Real.cos θ) * (2 * A.det + (A 0 0 - A 0 1) ^ 2 * (1 - Real.cos θ)) := by
  rw [ksw_norm_beta_sq, kswG, Matrix.det_fin_two, ← hs]
  have := Real.sin_sq_add_cos_sq θ
  have h2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
  have : (A 0 1 * Real.sin θ) ^ 2 = A 0 1 ^ 2 * (1 - Real.cos θ ^ 2) := by rw [mul_pow, h2]
  nlinarith [this]

section PD

variable {c B : ℝ} {A : Hessian}

theorem ksw_pd_diag (hA : A ∈ kswPDSet c B) : c ≤ A 0 0 ∧ c ≤ A 1 1 := by
  obtain ⟨-, -, h⟩ := hA
  have h0 := h ![1, 0]
  have h1 := h ![0, 1]
  simp at h0 h1
  exact ⟨by linarith, by linarith⟩

theorem ksw_pd_antidiag (hA : A ∈ kswPDSet c B) : 2 * c ≤ A 0 0 - 2 * A 0 1 + A 1 1 := by
  obtain ⟨hs, -, h⟩ := hA
  have h0 := h ![1, -1]
  simp at h0
  rw [← hs] at h0
  linarith

theorem ksw_pd_det (hc : 0 < c) (hA : A ∈ kswPDSet c B) : c ^ 2 ≤ A.det := by
  obtain ⟨ha, hd⟩ := ksw_pd_diag hA
  obtain ⟨hs, -, h⟩ := hA
  have h0 := h ![-(A 0 1), A 0 0]
  simp at h0
  rw [← hs] at h0
  rw [Matrix.det_fin_two, ← hs]
  have hpos : 0 < A 0 0 := by linarith
  by_contra hn
  push_neg at hn
  nlinarith [sq_nonneg (A 0 1), sq_nonneg (A 0 0), mul_pos hc hc, mul_pos hpos hc]

theorem ksw_G_bounds (hc : 0 < c) (hA : A ∈ kswPDSet c B) (θ : ℝ) :
    c ≤ kswG A θ ∧ kswG A θ ≤ 5 * B := by
  obtain ⟨ha, hd⟩ := ksw_pd_diag hA
  have hanti := ksw_pd_antidiag hA
  have hB := hA.2.1
  have hu0 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  have hu2 : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
  have h00 := hB 0 0
  have h01 := hB 0 1
  have h11 := hB 1 1
  rw [abs_le] at h00 h01 h11
  unfold kswG
  set u := 1 - Real.cos θ
  constructor
  · nlinarith [mul_nonneg hu0 (sub_nonneg.2 hd), mul_nonneg (sub_nonneg.2 hu2) (sub_nonneg.2 hd)]
  · nlinarith [mul_nonneg hu0 (sub_nonneg.2 hu2), mul_nonneg hu0 (by linarith : (0:ℝ) ≤ 2 * B + 0 + (A 0 0 - A 0 1) * 0 + (B - (A 0 0 - A 0 1)) + B),
      mul_nonneg (sub_nonneg.2 hu2) (by linarith : 0 ≤ B - (A 0 0 - A 0 1) + B)]

end PD

section Roots

variable {A : Hessian} {θ : ℝ}

theorem ksw_delta_sq (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (θ : ℝ) :
    kswDelta A θ ^ 2 = kswG A θ ^ 2 - ‖kswBeta A (kswCirc θ)‖ ^ 2 := by
  unfold kswDelta
  apply Real.sq_sqrt
  rw [ksw_disc_closed hs]
  have hu0 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
  positivity

theorem ksw_delta_nonneg (θ : ℝ) : 0 ≤ kswDelta A θ := Real.sqrt_nonneg _

theorem ksw_norm_beta_sq_eq (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (θ : ℝ) :
    ‖kswBeta A (kswCirc θ)‖ ^ 2 = (kswG A θ - kswDelta A θ) * (kswG A θ + kswDelta A θ) := by
  have := ksw_delta_sq hs hdet θ
  nlinarith

theorem ksw_delta_lt (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (hg : 0 < kswG A θ)
    (hβ : kswBeta A (kswCirc θ) ≠ 0) : kswDelta A θ < kswG A θ := by
  have h := ksw_norm_beta_sq_eq hs hdet θ
  have hn : 0 < ‖kswBeta A (kswCirc θ)‖ ^ 2 := by positivity
  have hδ := ksw_delta_nonneg (A := A) θ
  by_contra hcon
  push_neg at hcon
  nlinarith

theorem ksw_symbol_root {θ : ℝ} (hβ : kswBeta A (kswCirc θ) ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    kswModelSymbol A (kswCirc θ) ((t : ℂ) / kswBeta A (kswCirc θ)) =
      (t : ℂ) + (‖kswBeta A (kswCirc θ)‖ ^ 2 : ℝ) / t + 2 * (kswG A θ : ℂ) := by
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  unfold kswModelSymbol
  rw [ksw_beta_inv_circ, ksw_gamma_circ]
  set β := kswBeta A (kswCirc θ)
  have h1 : β * ((t : ℂ) / β) = t := by field_simp
  have h2 : (starRingEnd ℂ) β / ((t : ℂ) / β) = ((‖β‖ ^ 2 : ℝ) : ℂ) / t := by
    have : ((‖β‖ ^ 2 : ℝ) : ℂ) = β * (starRingEnd ℂ) β := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this]; field_simp
  rw [h1, h2]; ring

theorem ksw_root_plus_eq (θ : ℝ) :
    kswRootPlus A θ = (((-(kswG A θ) - kswDelta A θ : ℝ)) : ℂ) / kswBeta A (kswCirc θ) := by
  rw [kswRootPlus, ksw_gamma_circ]; push_cast; ring

theorem ksw_root_minus_eq (θ : ℝ) :
    kswRootMinus A θ = (((-(kswG A θ) + kswDelta A θ : ℝ)) : ℂ) / kswBeta A (kswCirc θ) := by
  rw [kswRootMinus, ksw_gamma_circ]; push_cast; ring

/-- `w_±` are roots of the model symbol (when `β(z) ≠ 0`). -/
theorem ksw_symbol_rootPlus (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (hg : 0 < kswG A θ)
    (hβ : kswBeta A (kswCirc θ) ≠ 0) :
    kswModelSymbol A (kswCirc θ) (kswRootPlus A θ) = 0 := by
  have hlt := ksw_delta_lt hs hdet hg hβ
  have hδ := ksw_delta_nonneg (A := A) θ
  rw [ksw_root_plus_eq, ksw_symbol_root hβ (by linarith)]
  have h := ksw_norm_beta_sq_eq hs hdet θ
  rw [h]
  have : (-(kswG A θ) - kswDelta A θ) ≠ 0 := by linarith
  have e : (kswG A θ - kswDelta A θ) * (kswG A θ + kswDelta A θ) / (-(kswG A θ) - kswDelta A θ)
      = -(kswG A θ) + kswDelta A θ := by field_simp; ring
  push_cast at e ⊢
  have e' : ((kswG A θ : ℂ) - kswDelta A θ) * ((kswG A θ : ℂ) + kswDelta A θ) /
      (-(kswG A θ : ℂ) - kswDelta A θ) = -(kswG A θ : ℂ) + kswDelta A θ := by exact_mod_cast e
  rw [e']; ring

theorem ksw_symbol_rootMinus (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (hg : 0 < kswG A θ)
    (hβ : kswBeta A (kswCirc θ) ≠ 0) :
    kswModelSymbol A (kswCirc θ) (kswRootMinus A θ) = 0 := by
  have hlt := ksw_delta_lt hs hdet hg hβ
  have hδ := ksw_delta_nonneg (A := A) θ
  rw [ksw_root_minus_eq, ksw_symbol_root hβ (by linarith)]
  have h := ksw_norm_beta_sq_eq hs hdet θ
  rw [h]
  have : (-(kswG A θ) + kswDelta A θ) ≠ 0 := by linarith
  have e : (kswG A θ - kswDelta A θ) * (kswG A θ + kswDelta A θ) / (-(kswG A θ) + kswDelta A θ)
      = -(kswG A θ) - kswDelta A θ := by field_simp; ring
  push_cast at e ⊢
  have e' : ((kswG A θ : ℂ) - kswDelta A θ) * ((kswG A θ : ℂ) + kswDelta A θ) /
      (-(kswG A θ : ℂ) + kswDelta A θ) = -(kswG A θ : ℂ) - kswDelta A θ := by exact_mod_cast e
  rw [e']; ring

/-- `w₊(z) \overline{w₋(z)} = 1` on the circle (when `β(z) ≠ 0`). -/
theorem ksw_root_prod (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det)
    (hβ : kswBeta A (kswCirc θ) ≠ 0) :
    kswRootPlus A θ * (starRingEnd ℂ) (kswRootMinus A θ) = 1 := by
  rw [ksw_root_plus_eq, ksw_root_minus_eq]
  have h := ksw_norm_beta_sq_eq hs hdet θ
  set β := kswBeta A (kswCirc θ)
  have hn : ((‖β‖ ^ 2 : ℝ) : ℂ) = β * (starRingEnd ℂ) β := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcβ : (starRingEnd ℂ) β ≠ 0 := by simpa using hβ
  have hh : (‖β‖ ^ 2 : ℝ) = (kswG A θ - kswDelta A θ) * (kswG A θ + kswDelta A θ) := h
  simp only [map_div₀, Complex.conj_ofReal]
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hβ hcβ), ← hn, hh]
  push_cast; ring

/-- `|w₋| ≤ 1 ≤ |w₊|` on the circle (when `β(z) ≠ 0` and `γ ≠ 0`). -/
theorem ksw_root_norm (hs : A 0 1 = A 1 0) (hdet : 0 ≤ A.det) (hg : 0 < kswG A θ)
    (hβ : kswBeta A (kswCirc θ) ≠ 0) :
    ‖kswRootMinus A θ‖ ≤ 1 ∧ 1 ≤ ‖kswRootPlus A θ‖ := by
  have hlt := ksw_delta_lt hs hdet hg hβ
  have hδ := ksw_delta_nonneg (A := A) θ
  have h := ksw_norm_beta_sq_eq hs hdet θ
  have hnb : 0 < ‖kswBeta A (kswCirc θ)‖ := norm_pos_iff.2 hβ
  rw [ksw_root_plus_eq, ksw_root_minus_eq, norm_div, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
  set n := ‖kswBeta A (kswCirc θ)‖
  constructor
  · rw [div_le_one hnb]
    nlinarith
  · rw [one_le_div hnb]
    nlinarith

end Roots

section Expansion

theorem ksw_circ_sub_one_le (θ : ℝ) : ‖kswCirc θ - 1‖ ≤ |θ| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  rw [kswCirc, mul_comm]; simpa using this

theorem ksw_circ_taylor {θ : ℝ} (hθ : |θ| ≤ 1) :
    ‖kswCirc θ - 1 - (θ : ℂ) * Complex.I‖ ≤ θ ^ 2 := by
  have h := Complex.norm_exp_sub_one_sub_id_le (x := (θ : ℂ) * Complex.I) (by simpa using hθ)
  simpa [kswCirc] using h

theorem ksw_one_sub_cos {θ : ℝ} (hθ : |θ| ≤ 1) :
    |(1 - Real.cos θ) - θ ^ 2 / 2| ≤ θ ^ 4 * (5 / 96) ∧ 0 ≤ 1 - Real.cos θ ∧
      1 - Real.cos θ ≤ θ ^ 2 := by
  have h := Real.cos_bound hθ
  have h4 : |θ| ^ 4 = θ ^ 4 := by
    have : |θ| ^ 4 = (|θ| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  rw [h4] at h
  have h2 : θ ^ 2 ≤ 1 := by nlinarith [abs_nonneg θ, sq_abs θ]
  have hθ4 : θ ^ 4 ≤ θ ^ 2 := by nlinarith [sq_nonneg θ]
  have e : (1 - Real.cos θ) - θ ^ 2 / 2 = -(Real.cos θ - (1 - θ ^ 2 / 2)) := by ring
  refine ⟨by rw [e, abs_neg]; exact h, by linarith [Real.cos_le_one θ], ?_⟩
  have := (abs_le.1 h).1
  nlinarith

theorem ksw_sq_sub_le_abs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y) ^ 2 ≤ |x ^ 2 - y ^ 2| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · rw [abs_of_nonpos (by nlinarith)]; nlinarith

theorem ksw_delta_approx {c B : ℝ} {A : Hessian} (hc : 0 < c) (hA : A ∈ kswPDSet c B) {θ : ℝ}
    (hθ : |θ| ≤ 1) :
    |kswDelta A θ - Real.sqrt A.det * (|θ|)| ≤ 3 * B * θ ^ 2 := by
  have hdet := ksw_pd_det hc hA
  have hdiag := ksw_pd_diag hA
  obtain ⟨hs, hB, -⟩ := hA
  obtain ⟨hcos, hu0, hu1⟩ := ksw_one_sub_cos hθ
  have hdet0 : 0 ≤ A.det := by nlinarith
  have hδ2 := ksw_delta_sq hs hdet0 θ
  rw [ksw_disc_closed hs] at hδ2
  have hδ := ksw_delta_nonneg (A := A) θ
  set δ := kswDelta A θ
  set Δ := Real.sqrt A.det
  have hΔ : 0 ≤ Δ := Real.sqrt_nonneg _
  have hΔ2 : Δ ^ 2 = A.det := Real.sq_sqrt hdet0
  set η := Δ * |θ| with hη
  have hη0 : 0 ≤ η := by positivity
  have hη2 : η ^ 2 = A.det * θ ^ 2 := by rw [hη, mul_pow, hΔ2, sq_abs]
  set u := 1 - Real.cos θ with hu
  have h00 := hB 0 0
  have h01 := hB 0 1
  have h11 := hB 1 1
  rw [abs_le] at h00 h01 h11
  have hBc : 0 ≤ B := by linarith [hdiag.1, h00.2]
  have hdetB : A.det ≤ B ^ 2 := by
    rw [Matrix.det_fin_two]
    nlinarith [mul_le_mul h00.2 h11.2 (by linarith [hdiag.2]) hBc, sq_nonneg (A 0 1), sq_nonneg (A 1 0),
      mul_self_nonneg (A 0 1), hs]
  have hab : (A 0 0 - A 0 1) ^ 2 ≤ 4 * B ^ 2 := by nlinarith [h00.1, h00.2, h01.1, h01.2]
  have hu2 : u ^ 2 ≤ θ ^ 4 := by nlinarith
  have hθ4 : 0 ≤ θ ^ 4 := by positivity
  obtain ⟨hl, hr⟩ := abs_le.1 hcos
  have hdiff : δ ^ 2 - η ^ 2 = A.det * (2 * u - θ ^ 2) + (A 0 0 - A 0 1) ^ 2 * u ^ 2 := by
    rw [hδ2, hη2]; ring
  have hb1 : |A.det * (2 * u - θ ^ 2)| ≤ B ^ 2 * (θ ^ 4 * (5 / 48)) := by
    rw [abs_mul, abs_of_nonneg hdet0]
    have : |2 * u - θ ^ 2| ≤ θ ^ 4 * (5 / 48) := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul hdetB this (abs_nonneg _) (sq_nonneg B)
  have hb2 : (A 0 0 - A 0 1) ^ 2 * u ^ 2 ≤ 4 * B ^ 2 * θ ^ 4 :=
    by
    have := mul_le_mul hab hu2 (sq_nonneg _) (by positivity)
    linarith
  have hb2' : 0 ≤ (A 0 0 - A 0 1) ^ 2 * u ^ 2 := by positivity
  have hsq : (δ - η) ^ 2 ≤ (3 * B * θ ^ 2) ^ 2 := by
    have hkey : |δ ^ 2 - η ^ 2| ≤ 5 * B ^ 2 * θ ^ 4 := by
      rw [hdiff]
      calc _ ≤ |A.det * (2 * u - θ ^ 2)| + |(A 0 0 - A 0 1) ^ 2 * u ^ 2| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_of_nonneg hb2']
          have := mul_nonneg (sq_nonneg B) hθ4
          linarith
    calc (δ - η) ^ 2 ≤ 5 * B ^ 2 * θ ^ 4 := (ksw_sq_sub_le_abs hδ hη0).trans hkey
      _ ≤ (3 * B * θ ^ 2) ^ 2 := by
        have := mul_nonneg (sq_nonneg B) hθ4
        linarith
  exact abs_le_of_sq_le_sq hsq (by positivity)

theorem ksw_pd_det_le {c B : ℝ} {A : Hessian} (hc : 0 < c) (hA : A ∈ kswPDSet c B) :
    A.det ≤ B ^ 2 := by
  have hdiag := ksw_pd_diag hA
  obtain ⟨hs, hB, -⟩ := hA
  have h00 := hB 0 0
  have h11 := hB 1 1
  rw [abs_le] at h00 h11
  have hBc : 0 ≤ B := by linarith [hdiag.1, h00.2]
  rw [Matrix.det_fin_two, ← hs]
  nlinarith [mul_le_mul h00.2 h11.2 (by linarith [hdiag.2]) hBc, sq_nonneg (A 0 1)]

theorem ksw_norm5 (t1 t2 t3 t4 t5 : ℂ) :
    ‖t1 + t2 - t3 + t4 + t5‖ ≤ ‖t1‖ + ‖t2‖ + ‖t3‖ + ‖t4‖ + ‖t5‖ := by
  have h1 := norm_add_le (t1 + t2 - t3 + t4) t5
  have h2 := norm_add_le (t1 + t2 - t3) t4
  have h3 := norm_sub_le (t1 + t2) t3
  have h4 := norm_add_le t1 t2
  linarith

/-- Root expansion with a sign parameter `ε` (`ε = 1` for `w₊`, `ε = -1` for `w₋`). -/
theorem ksw_root_expansion_aux {c B : ℝ} {A : Hessian} (hc : 0 < c) (hA : A ∈ kswPDSet c B)
    {θ : ℝ} (hθ : |θ| ≤ 1) (hθB : B * |θ| ≤ c / 2) {ε : ℝ} (hε : |ε| ≤ 1) :
    kswBeta A (kswCirc θ) ≠ 0 ∧
      ‖(((-(kswG A θ) - ε * kswDelta A θ : ℝ)) : ℂ) / kswBeta A (kswCirc θ) -
          (1 - Complex.I * ((A 0 1 / A 1 1 : ℝ) : ℂ) * (θ : ℂ) +
            ((ε * (Real.sqrt A.det / A 1 1) * |θ| : ℝ) : ℂ))‖
        ≤ (12 * B / c + 4 * B ^ 2 / c ^ 2) * θ ^ 2 := by
  have hdiag := ksw_pd_diag hA
  have hdetle := ksw_pd_det_le hc hA
  have happ := ksw_delta_approx hc hA hθ
  have hdet := ksw_pd_det hc hA
  have hA' := hA
  obtain ⟨hs, hB, -⟩ := hA'
  have h00 := hB 0 0
  have h01 := hB 0 1
  have h11 := hB 1 1
  rw [abs_le] at h00 h11
  have hBc : 0 ≤ B := by linarith [hdiag.1, h00.2]
  have hdc : 0 < A 1 1 := by linarith [hdiag.2]
  have hdet0 : 0 ≤ A.det := by nlinarith
  obtain ⟨hcos, hu0, hu1⟩ := ksw_one_sub_cos hθ
  have hz1 := ksw_circ_sub_one_le θ
  have hz2 := ksw_circ_taylor hθ
  set z := kswCirc θ with hz
  set d := A 1 1 with hd
  set b := A 0 1 with hb
  set a := A 0 0 with ha
  set δ := kswDelta A θ with hδ
  set Δ := Real.sqrt A.det with hΔ
  have hΔ0 : 0 ≤ Δ := Real.sqrt_nonneg _
  have hΔB : Δ ≤ B := by
    rw [hΔ]; exact Real.sqrt_le_iff.2 ⟨hBc, hdetle⟩
  have hbB : |b| ≤ B := h01
  have hθ0 : 0 ≤ |θ| := abs_nonneg θ
  have hθsq : |θ| * |θ| = θ ^ 2 := by rw [← sq, sq_abs]
  -- lower bound for β
  have hbz : ‖(b : ℂ) * (1 - z)‖ ≤ B * |θ| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev]
    exact mul_le_mul hbB hz1 (norm_nonneg _) hBc
  have hq : c / 2 ≤ ‖kswBeta A z‖ := by
    have : kswBeta A z = -((d : ℂ)) + (b : ℂ) * (1 - z) := rfl
    have h1 : ‖(d : ℂ)‖ - ‖(b : ℂ) * (1 - z)‖ ≤ ‖-((d : ℂ)) + (b : ℂ) * (1 - z)‖ := by
      have := norm_sub_norm_le (-((d : ℂ))) (-((b : ℂ) * (1 - z)))
      rw [norm_neg, norm_neg, sub_neg_eq_add] at this
      calc _ ≤ ‖-((d : ℂ)) - -((b : ℂ) * (1 - z))‖ := by
            simpa [norm_neg] using norm_sub_norm_le (-((d : ℂ))) (-((b : ℂ) * (1 - z)))
        _ = _ := by rw [sub_neg_eq_add]
    rw [this]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdc] at h1
    linarith [hdiag.2]
  have hβ : kswBeta A z ≠ 0 := by
    intro h; rw [h, norm_zero] at hq; linarith
  refine ⟨hβ, ?_⟩
  -- numerator identity
  set M : ℂ := (((-(kswG A θ) - ε * δ : ℝ)) : ℂ) -
      (1 - Complex.I * ((b / d : ℝ) : ℂ) * (θ : ℂ) + ((ε * (Δ / d) * |θ| : ℝ) : ℂ)) *
        kswBeta A z with hM
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdc.ne'
  have hid : M = -( (((a - b) * (1 - Real.cos θ) : ℝ) : ℂ) + (b : ℂ) * ((1 - z) + (θ : ℂ) * Complex.I)
      - Complex.I * (b : ℂ) ^ 2 * (θ : ℂ) * (1 - z) / (d : ℂ)
      + ((ε * (δ - Δ * |θ|) : ℝ) : ℂ)
      + ((ε * Δ * |θ| : ℝ) : ℂ) * (b : ℂ) * (1 - z) / (d : ℂ)) := by
    rw [hM, kswBeta, kswG]
    push_cast
    field_simp
    ring
  have hw : (((-(kswG A θ) - ε * δ : ℝ)) : ℂ) / kswBeta A z -
      (1 - Complex.I * ((b / d : ℝ) : ℂ) * (θ : ℂ) + ((ε * (Δ / d) * |θ| : ℝ) : ℂ))
      = M / kswBeta A z := by
    rw [hM]; field_simp
  rw [hw, norm_div, hid, norm_neg]
  have hb' := abs_le.1 hbB
  have hz1' : ‖1 - z‖ ≤ |θ| := by rw [norm_sub_rev]; exact hz1
  have hBθ : 0 ≤ B * |θ| := by positivity
  have ht1 : ‖(((a - b) * (1 - Real.cos θ) : ℝ) : ℂ)‖ ≤ 2 * B * θ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu0]
    have : |a - b| ≤ 2 * B := abs_le.2 ⟨by linarith [h00.1, hb'.2], by linarith [h00.2, hb'.1]⟩
    exact (mul_le_mul this hu1 hu0 (by positivity)).trans (le_of_eq (by ring))
  have ht2 : ‖(b : ℂ) * ((1 - z) + (θ : ℂ) * Complex.I)‖ ≤ B * θ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ‖(1 - z) + (θ : ℂ) * Complex.I‖ ≤ θ ^ 2 := by
      have e : (1 - z) + (θ : ℂ) * Complex.I = -(z - 1 - (θ : ℂ) * Complex.I) := by ring
      rw [e, norm_neg]; exact hz2
    exact mul_le_mul hbB this (norm_nonneg _) hBc
  have ht3 : ‖Complex.I * (b : ℂ) ^ 2 * (θ : ℂ) * (1 - z) / (d : ℂ)‖ ≤ B ^ 2 * θ ^ 2 / c := by
    have e : ‖Complex.I * (b : ℂ) ^ 2 * (θ : ℂ) * (1 - z) / (d : ℂ)‖ =
        |b| ^ 2 * |θ| * ‖1 - z‖ / d := by
      simp [norm_div, norm_mul, norm_pow, abs_of_pos hdc]
    rw [e]
    have h1 : |b| ^ 2 * |θ| * ‖1 - z‖ ≤ B ^ 2 * (|θ| * |θ|) := by
      have h2 : |b| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg b) hbB 2
      have h3 := mul_le_mul h2 hz1' (norm_nonneg _) (sq_nonneg B)
      calc |b| ^ 2 * |θ| * ‖1 - z‖ = |θ| * (|b| ^ 2 * ‖1 - z‖) := by ring
        _ ≤ |θ| * (B ^ 2 * |θ|) := mul_le_mul_of_nonneg_left h3 hθ0
        _ = B ^ 2 * (|θ| * |θ|) := by ring
    rw [hθsq] at h1
    exact div_le_div₀ (by positivity) h1 hc hdiag.2
  have ht4 : ‖((ε * (δ - Δ * |θ|) : ℝ) : ℂ)‖ ≤ 3 * B * θ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc |ε| * |δ - Δ * (|θ|)| ≤ 1 * (3 * B * θ ^ 2) :=
          mul_le_mul hε happ (abs_nonneg _) zero_le_one
      _ = _ := by ring
  have ht5 : ‖((ε * Δ * |θ| : ℝ) : ℂ) * (b : ℂ) * (1 - z) / (d : ℂ)‖ ≤ B ^ 2 * θ ^ 2 / c := by
    have e : ‖((ε * Δ * |θ| : ℝ) : ℂ) * (b : ℂ) * (1 - z) / (d : ℂ)‖ =
        |ε| * Δ * |θ| * |b| * ‖1 - z‖ / d := by
      simp [norm_div, norm_mul, abs_of_pos hdc, abs_of_nonneg hΔ0]
    rw [e]
    have h1 : |ε| * Δ * |θ| * |b| * ‖1 - z‖ ≤ B ^ 2 * (|θ| * |θ|) := by
      have h2 : |ε| * Δ ≤ 1 * B := mul_le_mul hε hΔB hΔ0 zero_le_one
      have h3 : |b| * ‖1 - z‖ ≤ B * |θ| := mul_le_mul hbB hz1' (norm_nonneg _) hBc
      calc |ε| * Δ * |θ| * |b| * ‖1 - z‖ = (|ε| * Δ) * |θ| * (|b| * ‖1 - z‖) := by ring
        _ ≤ (1 * B) * |θ| * (B * |θ|) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2 hθ0) h3 (by positivity) (by positivity)
        _ = _ := by ring
    rw [hθsq] at h1
    exact div_le_div₀ (by positivity) h1 hc hdiag.2
  have hS : ‖(((a - b) * (1 - Real.cos θ) : ℝ) : ℂ) + (b : ℂ) * ((1 - z) + (θ : ℂ) * Complex.I)
      - Complex.I * (b : ℂ) ^ 2 * (θ : ℂ) * (1 - z) / (d : ℂ)
      + ((ε * (δ - Δ * |θ|) : ℝ) : ℂ)
      + ((ε * Δ * |θ| : ℝ) : ℂ) * (b : ℂ) * (1 - z) / (d : ℂ)‖ ≤
      (6 * B + 2 * B ^ 2 / c) * θ ^ 2 := by
    refine (ksw_norm5 _ _ _ _ _).trans ?_
    have : B ^ 2 * θ ^ 2 / c + B ^ 2 * θ ^ 2 / c = 2 * B ^ 2 / c * θ ^ 2 := by ring
    nlinarith [ht1, ht2, ht3, ht4, ht5]
  calc _ ≤ _ / (c / 2) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hq
    _ ≤ ((6 * B + 2 * B ^ 2 / c) * θ ^ 2) / (c / 2) := by gcongr
    _ = _ := by field_simp; ring

/-- KSW Eq. (63), uniform over `A ∈ kswPDSet c B` with constants depending only on `(c, B)`:
for `|θ| ≤ θ₀` (here `θ = 2π r`), `β(e^{iθ}) ≠ 0` and
`w_±(e^{iθ}) = 1 − i (B*/Ã) θ ± (√det A / Ã) |θ| + O(θ²)`, with `A* = A₀₀`, `B* = A₀₁`,
`Ã = A₁₁`. -/
theorem ksw_roots_exp {c : ℝ} (B : ℝ) (hc : 0 < c) :
    ∃ K θ₀ : ℝ, 0 < K ∧ 0 < θ₀ ∧ ∀ A ∈ kswPDSet c B, ∀ θ : ℝ, |θ| ≤ θ₀ →
      kswBeta A (kswCirc θ) ≠ 0 ∧
      ‖kswRootPlus A θ - (1 - Complex.I * ((A 0 1 / A 1 1 : ℝ) : ℂ) * (θ : ℂ) +
          ((Real.sqrt A.det / A 1 1 * |θ| : ℝ) : ℂ))‖ ≤ K * θ ^ 2 ∧
      ‖kswRootMinus A θ - (1 - Complex.I * ((A 0 1 / A 1 1 : ℝ) : ℂ) * (θ : ℂ) -
          ((Real.sqrt A.det / A 1 1 * |θ| : ℝ) : ℂ))‖ ≤ K * θ ^ 2 := by
  set M := max B c with hM
  have hMc : c ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le hc hMc
  refine ⟨12 * M / c + 4 * M ^ 2 / c ^ 2, min 1 (c / (2 * M)), by positivity,
    lt_min one_pos (by positivity), fun A hA θ hθ => ?_⟩
  have hA' : A ∈ kswPDSet c M := by
    obtain ⟨hs, hB, hq⟩ := hA
    exact ⟨hs, fun i j => (hB i j).trans (le_max_left _ _), hq⟩
  have hθ1 : |θ| ≤ 1 := hθ.trans (min_le_left _ _)
  have hθB : M * |θ| ≤ c / 2 := by
    have h2 : |θ| ≤ c / (2 * M) := hθ.trans (min_le_right _ _)
    calc M * |θ| ≤ M * (c / (2 * M)) := mul_le_mul_of_nonneg_left h2 hM0.le
      _ = c / 2 := by field_simp
  obtain ⟨hβ, hp⟩ := ksw_root_expansion_aux hc hA' hθ1 hθB (ε := 1) (by simp)
  obtain ⟨-, hm⟩ := ksw_root_expansion_aux hc hA' hθ1 hθB (ε := -1) (by simp)
  refine ⟨hβ, ?_, ?_⟩
  · rw [ksw_root_plus_eq]
    simpa using hp
  · rw [ksw_root_minus_eq]
    have e : ((-(kswG A θ) + kswDelta A θ : ℝ) : ℂ) = ((-(kswG A θ) - (-1) * kswDelta A θ : ℝ) : ℂ) := by
      congr 1; ring
    rw [e]
    convert hm using 3
    push_cast; ring

/-- `w_±` are roots of the model symbol, `w₊ \overline{w₋} = 1`, and `|w₋| ≤ 1 ≤ |w₊|`, for
`A ∈ kswPDSet c B` whenever `β(e^{iθ}) ≠ 0`. -/
theorem ksw_roots_basic {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) {θ : ℝ}
    (hβ : kswBeta A (kswCirc θ) ≠ 0) :
    kswModelSymbol A (kswCirc θ) (kswRootPlus A θ) = 0 ∧
    kswModelSymbol A (kswCirc θ) (kswRootMinus A θ) = 0 ∧
    kswRootPlus A θ * (starRingEnd ℂ) (kswRootMinus A θ) = 1 ∧
    ‖kswRootMinus A θ‖ ≤ 1 ∧ 1 ≤ ‖kswRootPlus A θ‖ := by
  have hdet : 0 ≤ A.det := by nlinarith [ksw_pd_det hc hA, sq_nonneg c]
  have hg : 0 < kswG A θ := lt_of_lt_of_le hc (ksw_G_bounds hc hA θ).1
  have hs := hA.1
  exact ⟨ksw_symbol_rootPlus hs hdet hg hβ, ksw_symbol_rootMinus hs hdet hg hβ,
    ksw_root_prod hs hdet hβ, (ksw_root_norm hs hdet hg hβ).1, (ksw_root_norm hs hdet hg hβ).2⟩

end Expansion

end

end TiltedIsing.KSWDraft

end

