-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalizeBulk
public import TiltedIsing.Impl.KSW.KSWLocalizeModelDeriv
public import TiltedIsing.Impl.KSW.KSWNodeExtra
public import TiltedIsing.Impl.KSW.KSWWellShapedExtra
public import TiltedIsing.External.Defs.KSWTorusChart

/-! # KSW Lemma 6.3, S3/S4 (near-node part): scale, skewed log symbol, slice core

`kswScale c₀ E = ⌊c₀ √det E⌋` (the scale `n`), `kswPskew` (the paper's `p_skew`: `log P` in the
scaled coordinates `F = n E⁻¹` around a node), the linear-algebra facts about `F` for well-shaped
`E` (norm bounds `‖F v‖ ≍ c₀ max|v|`), and `ksw_slice_core`: along a line through a node
neighbourhood the fourth derivative of `log P` is `≤ K t⁻⁴` when `‖y‖ ≍ t`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix ContDiff

noncomputable section

/-- The scale `n = ⌊c₀ √det E⌋`. -/
def kswScale (c₀ : ℝ) (E : PeriodMatrix) : ℕ := ⌊c₀ * Real.sqrt (E.det : ℝ)⌋₊

/-- `log P` in the scaled coordinates `(r,s)` centred at the node `p`:
`log P(p · chart (F (r,s)))`. -/
def kswPskew (P : TorusPoint → ℝ) (E : PeriodMatrix) (n : ℕ) (p : TorusPoint) (v : ℝ × ℝ) : ℝ :=
  Real.log (P (p * torusChart (kswF E n v)))

theorem ksw_mul_torusChart {p : TorusPoint} (hp : unitTorus p) (y : I2 → ℝ) :
    p * torusChart y = torusChart (kswNodeCoord p + y) := by
  have h := ksw_torusChart_nodeCoord hp
  unfold torusChart kswNodeCoord at h ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply]
  rw [ksw_phase_add, ksw_phase_add, ksw_phase_phaseCoord hp.1, ksw_phase_phaseCoord hp.2]
  rfl

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

theorem KSWHyp.pskew_eq (hS : KSWHyp P zeros H) (j : Fin (m + 1)) (E : PeriodMatrix) (n : ℕ)
    (v : ℝ × ℝ) :
    kswPskew P E n (zeros j) v = Real.log ((P ∘ torusChart) (kswNodes zeros j + kswF E n v)) := by
  unfold kswPskew kswNodes
  rw [ksw_mul_torusChart (hS.2.2.2 j).1]
  rfl

/-- Along a line `s ↦ x + s w` near a node: fourth derivative of `log P` is `≤ K t⁻⁴`
when the displacement `y = x + t₀ w` satisfies `λ t ≤ ‖y‖ ≤ Λ t`, `‖w‖ ≤ 1`, `Λ ≤ δ`. -/
theorem ksw_slice_core (hS : KSWHyp P zeros H) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l Λ : ℝ, 0 < l → 0 < Λ → ∃ K : ℝ, ∀ (j : Fin (m + 1)) (x w : I2 → ℝ)
      (t₀ t : ℝ), 0 < t → t ≤ 1 → ‖w‖ ≤ 1 → l * t ≤ ‖x + t₀ • w‖ → ‖x + t₀ • w‖ ≤ Λ * t →
        Λ ≤ δ →
        |iteratedDeriv 4 (fun s : ℝ => Real.log ((P ∘ torusChart) (kswNodes zeros j + (x + s • w))))
          t₀| ≤ K / t ^ 4 := by
  obtain ⟨c, hc, δ, hδ, hnear⟩ := hS.near_lower
  obtain ⟨hB, B1, hB1, hq⟩ := hS.deriv_bounds
  obtain ⟨B2, h2⟩ := hB 2
  obtain ⟨B3, h3⟩ := hB 3
  obtain ⟨B4, h4⟩ := hB 4
  have hB2 : 0 ≤ B2 := (norm_nonneg _).trans (h2 0)
  have hB3 : 0 ≤ B3 := (norm_nonneg _).trans (h3 0)
  have hB4 : 0 ≤ B4 := (norm_nonneg _).trans (h4 0)
  refine ⟨δ, hδ, fun l Λ hl hΛ => ?_⟩
  set Bm : ℝ := max (B1 * Λ) (max B2 (max B3 B4)) with hBm
  have hBm0 : 0 ≤ Bm := (mul_nonneg hB1 hΛ.le).trans (le_max_left _ _)
  set c' : ℝ := c * l ^ 2 with hc'
  have hc'0 : 0 < c' := by positivity
  refine ⟨(6 * (Bm / c') ^ 4 + 12 * (Bm / c') ^ 3 + 7 * (Bm / c') ^ 2 + (Bm / c')),
    fun j x w t₀ t ht ht1 hw hlow hup hΛδ => ?_⟩
  have hF : ContDiff ℝ ∞ (P ∘ torusChart) := hS.contDiff
  set a : ℝ → ℝ := fun s => (P ∘ torusChart) ((kswNodes zeros j + x) + s • w) with ha
  have hfun : (fun s : ℝ => Real.log ((P ∘ torusChart) (kswNodes zeros j + (x + s • w)))) =
      fun s => Real.log (a s) := by
    funext s; simp only [ha, add_assoc]
  rw [hfun]
  have hacd : ContDiff ℝ ∞ a :=
    hF.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  set y : I2 → ℝ := x + t₀ • w with hy
  have hay : a t₀ = (P ∘ torusChart) (kswNodes zeros j + y) := by
    simp only [ha, hy, add_assoc]
  have hyδ : ‖y‖ ≤ δ := hup.trans (by nlinarith)
  have hlow' : c' * t ^ 2 ≤ a t₀ := by
    rw [hay]
    refine le_trans ?_ (hnear j y hyδ)
    have : (l * t) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
    nlinarith [hc'.le]
  have hnode : (P ∘ torusChart) (kswNodes zeros j) = 0 :=
    (hS.zero_iff _).2 ⟨j, 0, by ext i; simp [kswLat]⟩
  refine ksw_log_fourth_deriv_quadratic hacd (U := {s | 0 < a s})
    (isOpen_lt continuous_const hacd.continuous) (fun s hs => hs) (y := t₀)
    (lt_of_lt_of_le (by positivity) hlow') hc'0 hBm0 ht ht1 hlow' ?_ ?_
  · have h1 := ksw_iteratedDeriv_slice_le hF (kswNodes zeros j + x) w 1 t₀
    refine h1.trans ?_
    rw [norm_iteratedFDeriv_one, pow_one]
    have hpt : kswNodes zeros j + x + t₀ • w = kswNodes zeros j + y := by simp only [hy, add_assoc]
    rw [hpt]
    have := (hq _ hnode y).1
    calc ‖fderiv ℝ (P ∘ torusChart) (kswNodes zeros j + y)‖ * ‖w‖ ≤ (B1 * ‖y‖) * 1 :=
          mul_le_mul this hw (norm_nonneg _) (by positivity)
      _ ≤ B1 * (Λ * t) := by nlinarith
      _ ≤ Bm * t := by
          have : B1 * Λ ≤ Bm := le_max_left _ _
          nlinarith
  · intro i hi2 hi4
    have h1 := ksw_iteratedDeriv_slice_le hF (kswNodes zeros j + x) w i t₀
    refine h1.trans ?_
    have hwi : ‖w‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
    have hbd : ‖iteratedFDeriv ℝ i (P ∘ torusChart) (kswNodes zeros j + x + t₀ • w)‖ ≤ Bm := by
      interval_cases i
      · exact (h2 _).trans ((le_max_left B2 _).trans (le_max_right _ _))
      · exact (h3 _).trans ((le_max_left B3 B4).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact (h4 _).trans ((le_max_right B3 B4).trans ((le_max_right _ _).trans (le_max_right _ _)))
    calc _ ≤ Bm * 1 := mul_le_mul hbd hwi (by positivity) hBm0
      _ = Bm := mul_one _

/-! ### Linear algebra of `F = n E⁻¹` -/

theorem ksw_scale_bounds {c₀ : ℝ} (hc₀ : 0 < c₀) {E : PeriodMatrix}
    (hdet : 4 / c₀ ^ 2 ≤ (E.det : ℝ)) :
    2 ≤ c₀ * Real.sqrt (E.det : ℝ) ∧ (kswScale c₀ E : ℝ) ≤ c₀ * Real.sqrt (E.det : ℝ) ∧
      c₀ * Real.sqrt (E.det : ℝ) / 2 ≤ (kswScale c₀ E : ℝ) := by
  have h2 : 2 ≤ c₀ * Real.sqrt (E.det : ℝ) := by
    have hs : 2 / c₀ ≤ Real.sqrt (E.det : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have : (2 / c₀) ^ 2 = 4 / c₀ ^ 2 := by field_simp; norm_num
      rw [this]; exact hdet
    have := mul_le_mul_of_nonneg_left hs hc₀.le
    rwa [mul_div_cancel₀ _ hc₀.ne'] at this
  have hnn : 0 ≤ c₀ * Real.sqrt (E.det : ℝ) := by positivity
  refine ⟨h2, Nat.floor_le hnn, ?_⟩
  have := Nat.lt_floor_add_one (c₀ * Real.sqrt (E.det : ℝ))
  unfold kswScale
  linarith

theorem ksw_kswF_apply (E : PeriodMatrix) (n : ℕ) (v : ℝ × ℝ) (i : I2) :
    kswF E n v i = (n : ℝ) * ((realPeriod E)⁻¹ i 0 * v.1 + (realPeriod E)⁻¹ i 1 * v.2) := by
  fin_cases i <;> simp [kswF]

theorem ksw_kswF_decomp (E : PeriodMatrix) (n : ℕ) (r s : ℝ) :
    kswF E n (r, s) = r • kswF E n (1, 0) + s • kswF E n (0, 1) := by
  rw [kswF_eq, kswF_eq, kswF_eq]
  exact kswFMat_decomp E n r s

theorem ksw_kswF_upper {C : ℝ} {E : PeriodMatrix} (hw : wellShaped C E) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {n : ℕ} (hn : (n : ℝ) ≤ c₀ * Real.sqrt (E.det : ℝ)) {v : ℝ × ℝ} {t : ℝ} (h0 : |v.1| ≤ t)
    (h1 : |v.2| ≤ t) : ‖kswF E n v‖ ≤ 2 * c₀ * Real.sqrt C * t := by
  have hd : (0 : ℝ) < E.det := by exact_mod_cast hw.1
  have hsd : 0 < Real.sqrt (E.det : ℝ) := Real.sqrt_pos.2 hd
  have ht : 0 ≤ t := (abs_nonneg _).trans h0
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, ksw_kswF_apply, abs_mul, Nat.abs_cast]
  have e0 := kswRealPeriod_inv_entry_le hw i 0
  have e1 := kswRealPeriod_inv_entry_le hw i 1
  set q := Real.sqrt C / Real.sqrt (E.det : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hsum : |(realPeriod E)⁻¹ i 0 * v.1 + (realPeriod E)⁻¹ i 1 * v.2| ≤ 2 * q * t := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul e0 h0 (abs_nonneg _) hq0, mul_le_mul e1 h1 (abs_nonneg _) hq0]
  calc (n : ℝ) * |(realPeriod E)⁻¹ i 0 * v.1 + (realPeriod E)⁻¹ i 1 * v.2|
      ≤ (c₀ * Real.sqrt (E.det : ℝ)) * (2 * q * t) :=
        mul_le_mul hn hsum (abs_nonneg _) (by positivity)
    _ = 2 * c₀ * Real.sqrt C * t := by
        rw [hq]; field_simp

theorem ksw_kswF_lower {C : ℝ} (hC : 1 ≤ C) {E : PeriodMatrix} (hw : wellShaped C E) {c₀ : ℝ}
    (hc₀ : 0 < c₀) {n : ℕ} (hn : c₀ * Real.sqrt (E.det : ℝ) / 2 ≤ (n : ℝ))
    {v : ℝ × ℝ} {t : ℝ} (ht : t = max |v.1| |v.2|) :
    c₀ * t / (4 * Real.sqrt C) ≤ ‖kswF E n v‖ := by
  have hd : (0 : ℝ) < E.det := by exact_mod_cast hw.1
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.2 (by linarith)
  have ht0 : 0 ≤ t := by rw [ht]; exact (abs_nonneg _).trans (le_max_left _ _)
  have hinv := ksw_inv_lower hw ![v.1, v.2]
  set z := (realPeriod E)⁻¹ *ᵥ ![v.1, v.2] with hz
  have hy : ∀ i, kswF E n v i = (n : ℝ) * z i := by
    intro i; simp [kswF, hz]
  have hyn : (n : ℝ) ^ 2 * (z 0 ^ 2 + z 1 ^ 2) ≤ 2 * ‖kswF E n v‖ ^ 2 := by
    have a0 : |kswF E n v 0| ≤ ‖kswF E n v‖ := by
      simpa using norm_le_pi_norm (kswF E n v) 0
    have a1 : |kswF E n v 1| ≤ ‖kswF E n v‖ := by
      simpa using norm_le_pi_norm (kswF E n v) 1
    have b0 := sq_le_sq' (abs_le.1 a0).1 (abs_le.1 a0).2
    have b1 := sq_le_sq' (abs_le.1 a1).1 (abs_le.1 a1).2
    rw [hy] at b0 b1
    nlinarith
  have ht2 : t ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := by
    rcases max_choice |v.1| |v.2| with h | h
    · rw [ht, h, sq_abs]; nlinarith [sq_nonneg v.2]
    · rw [ht, h, sq_abs]; nlinarith [sq_nonneg v.1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hinv
  have h1 : t ^ 2 ≤ 2 * C * (E.det : ℝ) * (z 0 ^ 2 + z 1 ^ 2) := ht2.trans hinv
  have hn2 : c₀ ^ 2 * (E.det : ℝ) / 4 ≤ (n : ℝ) ^ 2 := by
    have : (c₀ * Real.sqrt (E.det : ℝ) / 2) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn 2
    have e : (c₀ * Real.sqrt (E.det : ℝ) / 2) ^ 2 = c₀ ^ 2 * (E.det : ℝ) / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hd.le]; norm_num
    linarith
  have h2 : c₀ ^ 2 * t ^ 2 / (16 * C) ≤ ‖kswF E n v‖ ^ 2 := by
    have hC0 : 0 < C := by linarith
    rw [div_le_iff₀ (by positivity)]
    have h3 : (n : ℝ) ^ 2 * t ^ 2 ≤ 2 * C * (E.det : ℝ) * ((n : ℝ) ^ 2 * (z 0 ^ 2 + z 1 ^ 2)) := by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg (n : ℝ))
      nlinarith
    have h4 : (n : ℝ) ^ 2 * t ^ 2 ≤ 2 * C * (E.det : ℝ) * (2 * ‖kswF E n v‖ ^ 2) :=
      h3.trans (mul_le_mul_of_nonneg_left hyn (by positivity))
    have h5 : c₀ ^ 2 * (E.det : ℝ) / 4 * t ^ 2 ≤ (n : ℝ) ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_right hn2 (sq_nonneg t)
    nlinarith [mul_pos hC0 hd]
  have h6 : (c₀ * t / (4 * Real.sqrt C)) ^ 2 ≤ ‖kswF E n v‖ ^ 2 := by
    have : (c₀ * t / (4 * Real.sqrt C)) ^ 2 = c₀ ^ 2 * t ^ 2 / (16 * C) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; norm_num
    rw [this]; exact h2
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) (by norm_num)).1 h6

end

end TiltedIsing.KSWDraft

