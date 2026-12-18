-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalizeErr
public import TiltedIsing.Impl.KSW.KSWLocalizeAway

/-! # KSW Lemma 6.3: far cells

If the cell of the chart point `x` (of half-width `3h/2`) avoids every near copy of the nodes, then
`|kswErr P E n x| ≤ K h⁴` (`ksw_loc_logP_slice_away`, `ksw_cell_log`, `KSWHyp.away_lower`,
`ksw_kswF_lower`, `ksw_kswF_upper`). -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set
open scoped Classical Matrix ContDiff

noncomputable section

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

theorem kswF_sub (E : PeriodMatrix) (n : ℕ) (a b : ℝ × ℝ) :
    kswF E n (a.1 - b.1, a.2 - b.2) = kswF E n a - kswF E n b := by
  rw [kswF_eq, kswF_eq, kswF_eq, ← Matrix.mulVec_sub]
  congr 1
  ext i; fin_cases i <;> simp

/-- `F = n E⁻¹` is surjective. -/
theorem ksw_kswF_surj {E : PeriodMatrix} (hE : 0 < E.det) {n : ℕ} (hn : 0 < n) (u : I2 → ℝ) :
    ∃ w : ℝ × ℝ, kswF E n w = u := by
  have hdet : IsUnit (realPeriod E).det := by
    rw [kswRealPeriod_det]; exact isUnit_iff_ne_zero.mpr (by exact_mod_cast hE.ne')
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨((n : ℝ)⁻¹ * (realPeriod E *ᵥ u) 0, (n : ℝ)⁻¹ * (realPeriod E *ᵥ u) 1), ?_⟩
  have e : (![(n : ℝ)⁻¹ * (realPeriod E *ᵥ u) 0, (n : ℝ)⁻¹ * (realPeriod E *ᵥ u) 1] : I2 → ℝ) =
      (n : ℝ)⁻¹ • (realPeriod E *ᵥ u) := by
    ext i; fin_cases i <;> simp
  unfold kswF
  simp only
  rw [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec, smul_smul, mul_inv_cancel₀ hn', one_smul]

theorem ksw_contDiff_chartF (hS : KSWHyp P zeros H) (x : I2 → ℝ) (E : PeriodMatrix) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => (P ∘ torusChart) (x + kswF E n (p.1, p.2))) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => x + kswF E n (p.1, p.2)) := by
    rw [show (fun p : ℝ × ℝ => x + kswF E n (p.1, p.2)) =
      fun p => x + (p.1 • kswF E n (1, 0) + p.2 • kswF E n (0, 1)) from by
        funext p; rw [← ksw_kswF_decomp]]
    exact contDiff_const.add ((contDiff_fst.smul contDiff_const).add
      (contDiff_snd.smul contDiff_const))
  exact hS.contDiff.comp h1

/-- The cell of a far point avoids every node. -/
theorem ksw_far_avoid {C' : ℝ} (hC1 : 1 ≤ C') {E : PeriodMatrix} (hw : wellShaped C' E) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hdet : 144 / c₀ ^ 2 ≤ (E.det : ℝ)) (x : I2 → ℝ)
    (hfar : ∀ (j : Fin (m + 1)) (k : I2 → ℤ) (w : ℝ × ℝ),
            x = kswNodes zeros j + kswLat k + kswF E (kswScale c₀ E) w → 1 / 2 < max |w.1| |w.2|)
    (x' y' : ℝ) (hx' : |x'| ≤ 3 * (1 / (kswScale c₀ E : ℝ)) / 2)
    (hy' : |y'| ≤ 3 * (1 / (kswScale c₀ E : ℝ)) / 2) (j : Fin (m + 1)) (k : I2 → ℤ) :
    c₀ / (16 * Real.sqrt C') ≤
      ‖(x + kswF E (kswScale c₀ E) (x', y')) - (kswNodes zeros j + kswLat k)‖ := by
  have hsC : 1 ≤ Real.sqrt C' := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC1
  have hdet4 : 4 / c₀ ^ 2 ≤ (E.det : ℝ) := by
    refine le_trans ?_ hdet
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨-, hlo⟩ := ksw_E_data hC1 hw hc₀ hdet4
  obtain ⟨h2, hn1, hn2⟩ := ksw_scale_bounds hc₀ hdet4
  set n := kswScale c₀ E with hn
  have hn6 : (6 : ℝ) ≤ n := by
    have hs : 12 / c₀ ≤ Real.sqrt (E.det : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have : (12 / c₀) ^ 2 = 144 / c₀ ^ 2 := by field_simp; norm_num
      rw [this]; exact hdet
    have := mul_le_mul_of_nonneg_left hs hc₀.le
    rw [mul_div_cancel₀ _ hc₀.ne'] at this
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnpos : 0 < n := by exact_mod_cast hn0
  have hh6 : 1 / (n : ℝ) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ hn0 (by norm_num)]; linarith
  by_contra hlt
  rw [not_le] at hlt
  set u := (x + kswF E n (x', y')) - (kswNodes zeros j + kswLat k) with hu
  obtain ⟨w0, hw0⟩ := ksw_kswF_surj hw.1 hnpos u
  have hlow := hlo w0 (max |w0.1| |w0.2|) rfl
  rw [hw0] at hlow
  have ht0 : max |w0.1| |w0.2| < 1 / 4 := by
    have h1 : c₀ * max |w0.1| |w0.2| / (4 * Real.sqrt C') < c₀ / (16 * Real.sqrt C') :=
      lt_of_le_of_lt hlow hlt
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    have h3 : c₀ * (max |w0.1| |w0.2| * (16 * Real.sqrt C')) <
        c₀ * (4 * Real.sqrt C') := by linarith
    have h4 := lt_of_mul_lt_mul_left h3 hc₀.le
    have h5 := lt_of_mul_lt_mul_right (by linarith : max |w0.1| |w0.2| * 16 * Real.sqrt C' <
        4 * Real.sqrt C') (by positivity)
    linarith
  have hx : x = kswNodes zeros j + kswLat k + kswF E n (w0.1 - x', w0.2 - y') := by
    have := kswF_sub E n w0 (x', y')
    simp only at this
    rw [this, hw0, hu]
    abel
  have h6 := hfar j k _ hx
  have hb1 : |w0.1 - x'| ≤ |w0.1| + |x'| := abs_sub _ _
  have hb2 : |w0.2 - y'| ≤ |w0.2| + |y'| := abs_sub _ _
  have a1 := le_max_left |w0.1| |w0.2|
  have a2 := le_max_right |w0.1| |w0.2|
  have : max |w0.1 - x'| |w0.2 - y'| ≤ 1 / 2 := by
    refine max_le ?_ ?_ <;> linarith
  linarith

/-- Fourth derivative bound for the slices of the far cell. -/
theorem ksw_far_deriv {E : PeriodMatrix} {n : ℕ} {x : I2 → ℝ} {δ K1 B : ℝ} (hK1 : 0 ≤ K1)
    (hv1 : ‖kswF E n (1, 0)‖ ≤ B) (hv2 : ‖kswF E n (0, 1)‖ ≤ B)
    (hslice : ∀ (x v : I2 → ℝ) (t : ℝ),
      (∀ (j : Fin (m + 1)) (k : I2 → ℤ), δ ≤ ‖(x + t • v) - (kswNodes zeros j + kswLat k)‖) →
        |iteratedDeriv 4 (fun s : ℝ => Real.log ((P ∘ torusChart) (x + s • v))) t| ≤ K1 * ‖v‖ ^ 4)
    (x' y' : ℝ)
    (hcell : ∀ (j : Fin (m + 1)) (k : I2 → ℤ),
      δ ≤ ‖(x + kswF E n (x', y')) - (kswNodes zeros j + kswLat k)‖) :
    |iteratedDeriv 4 (fun r' => Real.log ((P ∘ torusChart) (x + kswF E n (r', y')))) x'| ≤
        K1 * B ^ 4 ∧
      |iteratedDeriv 4 (fun s' => Real.log ((P ∘ torusChart) (x + kswF E n (x', s')))) y'| ≤
        K1 * B ^ 4 := by
  have hp4 : ∀ v : I2 → ℝ, ‖v‖ ≤ B → K1 * ‖v‖ ^ 4 ≤ K1 * B ^ 4 := fun v hv =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 4) hK1
  constructor
  · have e : (fun r' => Real.log ((P ∘ torusChart) (x + kswF E n (r', y')))) =
        fun s : ℝ => Real.log ((P ∘ torusChart) ((x + y' • kswF E n (0, 1)) +
          s • kswF E n (1, 0))) := by
      funext r'
      rw [ksw_kswF_decomp E n r' y']
      congr 2
      abel
    rw [e]
    refine (hslice (x + y' • kswF E n (0, 1)) (kswF E n (1, 0)) x' ?_).trans (hp4 _ hv1)
    intro j k
    rw [show (x + y' • kswF E n (0, 1)) + x' • kswF E n (1, 0) = x + kswF E n (x', y') by
      rw [ksw_kswF_decomp E n x' y']; abel]
    exact hcell j k
  · have e : (fun s' => Real.log ((P ∘ torusChart) (x + kswF E n (x', s')))) =
        fun s : ℝ => Real.log ((P ∘ torusChart) ((x + x' • kswF E n (1, 0)) +
          s • kswF E n (0, 1))) := by
      funext s'
      rw [ksw_kswF_decomp E n x' s']
      congr 2
      abel
    rw [e]
    refine (hslice (x + x' • kswF E n (1, 0)) (kswF E n (0, 1)) y' ?_).trans (hp4 _ hv2)
    intro j k
    rw [show (x + x' • kswF E n (1, 0)) + y' • kswF E n (0, 1) = x + kswF E n (x', y') by
      rw [ksw_kswF_decomp E n x' y']; abel]
    exact hcell j k

theorem ksw_err_far (hS : KSWHyp P zeros H) (C : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₁ → ∃ K D : ℝ, 0 ≤ K ∧ 0 < D ∧
      ∀ E : PeriodMatrix, wellShaped C E → D ≤ (E.det : ℝ) → ∀ x : I2 → ℝ,
        (∀ (j : Fin (m + 1)) (k : I2 → ℤ) (w : ℝ × ℝ),
            x = kswNodes zeros j + kswLat k + kswF E (kswScale c₀ E) w → 1 / 2 < max |w.1| |w.2|) →
        |kswErr P E (kswScale c₀ E) x| ≤ K * (1 / (kswScale c₀ E : ℝ)) ^ 4 := by
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  have hsC : 1 ≤ Real.sqrt C' := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC1
  refine ⟨1, one_pos, fun c₀ hc₀ _ => ?_⟩
  have hδ : 0 < c₀ / (16 * Real.sqrt C') := by positivity
  obtain ⟨c, hc, hcl⟩ := hS.away_lower hδ
  obtain ⟨K1, hK1, hslice⟩ := ksw_loc_logP_slice_away hS hδ
  set M : ℝ := K1 * (2 * c₀ * Real.sqrt C') ^ 4 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨2 * M / 180, max (144 / c₀ ^ 2) 1, by positivity, by positivity, ?_⟩
  intro E hw hdet0 x hfar
  have hdet : 144 / c₀ ^ 2 ≤ (E.det : ℝ) := (le_max_left _ _).trans hdet0
  have hdet4 : 4 / c₀ ^ 2 ≤ (E.det : ℝ) := by
    refine le_trans ?_ hdet
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hw' : wellShaped C' E := kswWellShaped_mono (le_max_left _ _) hw
  obtain ⟨hup, -⟩ := ksw_E_data hC1 hw' hc₀ hdet4
  obtain ⟨h2, hn1, hn2⟩ := ksw_scale_bounds hc₀ hdet4
  set n := kswScale c₀ E with hn
  have hn0 : (0 : ℝ) < n := by
    have : 0 < c₀ * Real.sqrt (E.det : ℝ) / 2 := by
      have hd0 : (0 : ℝ) < E.det := by exact_mod_cast hw.1
      positivity
    linarith
  set h : ℝ := 1 / (n : ℝ) with hh
  have hhpos : 0 < h := by positivity
  have hcell := ksw_far_avoid hC1 hw' hc₀ hdet x hfar (zeros := zeros)
  have hposAt : ∀ x' y' : ℝ, |x'| ≤ 3 * h / 2 → |y'| ≤ 3 * h / 2 →
      0 < (P ∘ torusChart) (x + kswF E n (x', y')) := fun x' y' hx' hy' =>
    lt_of_lt_of_le hc (hcl _ (fun j k => hcell x' y' hx' hy' j k))
  have hv1 : ‖kswF E n (1, 0)‖ ≤ 2 * c₀ * Real.sqrt C' := by
    simpa using hup (1, 0) 1 (by simp) (by simp)
  have hv2 : ‖kswF E n (0, 1)‖ ≤ 2 * c₀ * Real.sqrt C' := by
    simpa using hup (0, 1) 1 (by simp) (by simp)
  have hbound : ∀ x' y' : ℝ, |x'| ≤ h → |y'| ≤ h →
      |iteratedDeriv 4 (fun r' => Real.log ((P ∘ torusChart) (x + kswF E n (r', y')))) x'| ≤ M ∧
      |iteratedDeriv 4 (fun s' => Real.log ((P ∘ torusChart) (x + kswF E n (x', s')))) y'| ≤ M :=
    fun x' y' hx' hy' => ksw_far_deriv hK1 hv1 hv2 hslice x' y'
      (fun j k => hcell x' y' (by linarith) (by linarith) j k)
  have hΦ := ksw_contDiff_chartF hS x E n
  have key := ksw_cell_log (Φ := fun r s => (P ∘ torusChart) (x + kswF E n (r, s))) hΦ
    (x := 0) (y := 0) (h := h) (M1 := M) (M2 := M) hhpos
    (fun x'' hx'' y'' hy'' => hposAt x'' y''
      (abs_le.2 ⟨by linarith [hx''.1], by linarith [hx''.2]⟩)
      (abs_le.2 ⟨by linarith [hy''.1], by linarith [hy''.2]⟩))
    (fun y' hy' x' hx' => (hbound x' y' (abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
      (abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)).1)
    (fun x' hx' y' hy' => (hbound x' y' (abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
      (abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)).2)
  unfold kswErr
  rw [abs_sub_comm]
  refine key.trans (le_of_eq ?_)
  rw [hh]; ring

end

end TiltedIsing.KSWDraft

