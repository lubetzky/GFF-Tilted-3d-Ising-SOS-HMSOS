-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalizeNear
public import TiltedIsing.Impl.KSW.KSWSimpson

/-! # KSW Lemma 6.3: Simpson cell errors for `log P_skew` and `log P̃` away from the node

For a lattice cell `[x-h,x+h] × [y-h,y+h]` with `4h ≤ t := max |x| |y| ≤ 1/2` the Simpson error
`|avg − Simp|` of `kswPskew` (resp. `kswPrect`) is at most `K h⁴ / t⁴` (`ksw_simpson_cell` with the
`t⁻⁴` derivative bounds of `ksw_loc_deriv_near`). -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set
open scoped Classical Matrix ContDiff

noncomputable section

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

theorem ksw_max_near {x y x' y' a : ℝ} (hx : |x' - x| ≤ a) (hy : |y' - y| ≤ a) :
    max |x| |y| - a ≤ max |x'| |y'| ∧ max |x'| |y'| ≤ max |x| |y| + a := by
  have h1 : |x| - a ≤ |x'| := by
    have := abs_sub_abs_le_abs_sub x x'; rw [abs_sub_comm] at this; linarith
  have h2 : |y| - a ≤ |y'| := by
    have := abs_sub_abs_le_abs_sub y y'; rw [abs_sub_comm] at this; linarith
  have h3 : |x'| ≤ |x| + a := by
    have := abs_sub_abs_le_abs_sub x' x; linarith
  have h4 : |y'| ≤ |y| + a := by
    have := abs_sub_abs_le_abs_sub y' y; linarith
  constructor
  · rcases max_choice |x| |y| with h | h <;> rw [h]
    · exact (sub_le_sub_right (le_refl _) _).trans (h1.trans (le_max_left _ _))
    · exact h2.trans (le_max_right _ _)
  · exact max_le (h3.trans (by linarith [le_max_left |x| |y|]))
      (h4.trans (by linarith [le_max_right |x| |y|]))

/-- Abstract Simpson cell estimate for `log Φ`, `Φ` smooth and positive near the cell. -/
theorem ksw_cell_log {Φ : ℝ → ℝ → ℝ} (hΦ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Φ p.1 p.2))
    {x y h M1 M2 : ℝ} (hh : 0 < h)
    (hpos : ∀ x'' ∈ Ioo (x - h - h / 2) (x + h + h / 2), ∀ y'' ∈ Ioo (y - h - h / 2) (y + h + h / 2),
      0 < Φ x'' y'')
    (hM1 : ∀ y' ∈ Icc (y - h) (y + h), ∀ x' ∈ Icc (x - h) (x + h),
      |iteratedDeriv 4 (fun x'' => Real.log (Φ x'' y')) x'| ≤ M1)
    (hM2 : ∀ x' ∈ Icc (x - h) (x + h), ∀ y' ∈ Icc (y - h) (y + h),
      |iteratedDeriv 4 (fun y'' => Real.log (Φ x' y'')) y'| ≤ M2) :
    |kswCellAvg2 (fun r s => Real.log (Φ r s)) x y h - kswSimp2 (fun r s => Real.log (Φ r s)) x y h|
      ≤ h ^ 4 / 180 * (M1 + M2) := by
  have h4 : (4 : ℕ∞ω) ≤ ∞ := by simp
  have hcell : ∀ x' ∈ Icc (x - h) (x + h), x' ∈ Ioo (x - h - h / 2) (x + h + h / 2) :=
    fun x' hx' => ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hcelly : ∀ y' ∈ Icc (y - h) (y + h), y' ∈ Ioo (y - h - h / 2) (y + h + h / 2) :=
    fun y' hy' => ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
  have hcd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Real.log (Φ p.1 p.2))
      (Ioo (x - h - h / 2) (x + h + h / 2) ×ˢ Ioo (y - h - h / 2) (y + h + h / 2)) :=
    hΦ.contDiffOn.log (fun p hp => (hpos p.1 hp.1 p.2 hp.2).ne')
  refine ksw_simpson_cell (U1 := Ioo (x - h - h / 2) (x + h + h / 2))
    (U2 := Ioo (y - h - h / 2) (y + h + h / 2)) hh ?_ isOpen_Ioo isOpen_Ioo hcell hcelly
    ?_ ?_ hM1 hM2
  · exact hcd.continuousOn.mono fun p hp => ⟨hcell _ hp.1, hcelly _ hp.2⟩
  · intro y' hy'
    have : ContDiff ℝ ∞ (fun x' => Φ x' y') := hΦ.comp (contDiff_id.prodMk contDiff_const)
    exact (this.contDiffOn.log (fun x' hx' => (hpos x' hx' y' (hcelly y' hy')).ne')).of_le
      h4
  · intro x' hx'
    have : ContDiff ℝ ∞ (fun y'' => Φ x' y'') := hΦ.comp (contDiff_const.prodMk contDiff_id)
    exact (this.contDiffOn.log (fun y'' hy'' => (hpos x' (hcell x' hx') y'' hy'').ne')).of_le
      h4

theorem ksw_div_pow_le {K t t' : ℝ} (hK : 0 ≤ K) (ht : 0 < t) (h : 3 * t / 4 ≤ t') :
    K / t' ^ 4 ≤ 4 * K / t ^ 4 := by
  have h0 : 0 < 3 * t / 4 := by positivity
  have h1 : (3 * t / 4) ^ 4 ≤ t' ^ 4 := pow_le_pow_left₀ h0.le h 4
  calc K / t' ^ 4 ≤ K / (3 * t / 4) ^ 4 := div_le_div_of_nonneg_left hK (by positivity) h1
    _ ≤ 4 * K / t ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (3 * t / 4) ^ 4 = 81 / 256 * t ^ 4 := by ring
        rw [this]; nlinarith [mul_nonneg hK (pow_nonneg ht.le 4)]

/-- Simpson cell error of `kswPrect` away from the origin. -/
theorem ksw_cell_prect {cc B : ℝ} (hcc : 0 < cc) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A ∈ kswPDSet cc B, ∀ x y h : ℝ, 0 < h → 4 * h ≤ max |x| |y| →
      max |x| |y| ≤ 1 / 2 →
        |kswCellAvg2 (kswPrect A) x y h - kswSimp2 (kswPrect A) x y h| ≤
          K * h ^ 4 / max |x| |y| ^ 4 := by
  obtain ⟨K0, hK0, hK⟩ := ksw_prect_log4 hcc (B := B)
  refine ⟨K0, hK0, fun A hA x y h hh h4t ht2 => ?_⟩
  set t := max |x| |y| with htdef
  have ht0 : 0 < t := by linarith
  have hfun : kswPrect A = fun r s =>
      Real.log (kswR (A 0 0) (A 1 1) (A 0 1) (2 * Real.pi * r) (2 * Real.pi * s)) := by
    funext r s; exact ksw_prect_eq A r s
  rw [hfun]
  have hΦ : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      kswR (A 0 0) (A 1 1) (A 0 1) (2 * Real.pi * p.1) (2 * Real.pi * p.2)) := by
    unfold kswR; fun_prop
  have hℓ : 0 < 8 * cc ^ 2 / (9 * max B 1) :=
    by have : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _); positivity
  have hbound : ∀ x' y' : ℝ, |x' - x| ≤ h → |y' - y| ≤ h →
      |iteratedDeriv 4 (fun r' => Real.log (kswR (A 0 0) (A 1 1) (A 0 1) (2 * Real.pi * r')
        (2 * Real.pi * y'))) x'| ≤ 4 * K0 / t ^ 4 ∧
      |iteratedDeriv 4 (fun s' => Real.log (kswR (A 0 0) (A 1 1) (A 0 1) (2 * Real.pi * x')
        (2 * Real.pi * s'))) y'| ≤ 4 * K0 / t ^ 4 := by
    intro x' y' hx' hy'
    obtain ⟨hlo, hup⟩ := ksw_max_near hx' hy'
    set t' := max |x'| |y'| with ht'
    have ht'lo : 3 * t / 4 ≤ t' := by linarith
    have ht'0 : 0 < t' := by linarith
    have ht'1 : t' ≤ 3 / 4 := by linarith
    obtain ⟨b1, b2⟩ := hK A hA x' y' t' (le_max_left _ _) (le_max_right _ _) ht' ht'0 ht'1
    simp only [← ksw_prect_eq]
    exact ⟨b1.trans (ksw_div_pow_le hK0 ht0 ht'lo), b2.trans (ksw_div_pow_le hK0 ht0 ht'lo)⟩
  have := ksw_cell_log hΦ (x := x) (y := y) (h := h) (M1 := 4 * K0 / t ^ 4) (M2 := 4 * K0 / t ^ 4)
    hh ?_ (fun y' hy' x' hx' => (hbound x' y' (abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
      (abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)).1)
    (fun x' hx' y' hy' => (hbound x' y' (abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
      (abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)).2)
  · refine this.trans ?_
    have : h ^ 4 / 180 * (4 * K0 / t ^ 4 + 4 * K0 / t ^ 4) ≤ K0 * h ^ 4 / t ^ 4 := by
      rw [show h ^ 4 / 180 * (4 * K0 / t ^ 4 + 4 * K0 / t ^ 4) = (2 * K0 * h ^ 4 / 45) / t ^ 4 by
        field_simp; ring]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hK0 (pow_nonneg hh.le 4)])
        (by positivity)
    exact this
  · intro x'' hx'' y'' hy''
    obtain ⟨hlo, hup⟩ := ksw_max_near (x := x) (y := y) (x' := x'') (y' := y'') (a := 3 * h / 2)
      (abs_le.2 ⟨by linarith [hx''.1], by linarith [hx''.2]⟩)
      (abs_le.2 ⟨by linarith [hy''.1], by linarith [hy''.2]⟩)
    have := ksw_prect_lower hcc hA (r := x'') (s := y'') (t := max |x''| |y''|) rfl
      (by linarith)
    exact lt_of_lt_of_le (by have : 0 < max |x''| |y''| := by linarith
                             positivity) this

/-- Simpson cell error of `kswPskew` away from the node. -/
theorem ksw_cell_pskew (hS : KSWHyp P zeros H) (C : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₁ → ∃ K D : ℝ, 0 ≤ K ∧ 0 < D ∧
      ∀ E : PeriodMatrix, wellShaped C E → D ≤ (E.det : ℝ) → ∀ (j : Fin (m + 1)) (x y h : ℝ),
        0 < h → 4 * h ≤ max |x| |y| → max |x| |y| ≤ 1 / 2 →
          |kswCellAvg2 (fun r s => kswPskew P E (kswScale c₀ E) (zeros j) (r, s)) x y h -
              kswSimp2 (fun r s => kswPskew P E (kswScale c₀ E) (zeros j) (r, s)) x y h| ≤
            K * h ^ 4 / max |x| |y| ^ 4 := by
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  have hsC : 1 ≤ Real.sqrt C' := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC1
  obtain ⟨c₁, hc₁, hS3⟩ := ksw_loc_deriv_near hS C
  obtain ⟨c4, hc4, δ4, hδ4, hnear⟩ := hS.near_lower
  refine ⟨min c₁ (min δ4 1 / (2 * Real.sqrt C')), lt_min hc₁ (by positivity),
    fun c₀ hc₀ hc₀₁ => ?_⟩
  have hc₀a : c₀ ≤ c₁ := hc₀₁.trans (min_le_left _ _)
  have hc₀2 : 2 * c₀ * Real.sqrt C' ≤ min δ4 1 := by
    have := mul_le_mul_of_nonneg_right (hc₀₁.trans (min_le_right _ _))
      (by positivity : 0 ≤ 2 * Real.sqrt C')
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  obtain ⟨K, D, hK, hD, hS3'⟩ := hS3 c₀ hc₀ hc₀a
  refine ⟨K, max D (4 / c₀ ^ 2), hK.le, lt_of_lt_of_le hD (le_max_left _ _),
    fun E hw hdet0 j x y h hh h4t ht2 => ?_⟩
  have hdet : D ≤ (E.det : ℝ) := (le_max_left _ _).trans hdet0
  have hw' : wellShaped C' E := kswWellShaped_mono (le_max_left _ _) hw
  have hD' : 4 / c₀ ^ 2 ≤ (E.det : ℝ) := (le_max_right _ _).trans hdet0
  set t := max |x| |y| with htdef
  have ht0 : 0 < t := by linarith
  obtain ⟨hup, hlo⟩ := ksw_E_data hC1 hw' hc₀ hD'
  have hfun : (fun r s => kswPskew P E (kswScale c₀ E) (zeros j) (r, s)) = fun r s =>
      Real.log ((P ∘ torusChart) (kswNodes zeros j + kswF E (kswScale c₀ E) (r, s))) := by
    funext r s; exact hS.pskew_eq j E _ (r, s)
  rw [hfun]
  have hΦ : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      (P ∘ torusChart) (kswNodes zeros j + kswF E (kswScale c₀ E) (p.1, p.2))) := by
    have e : (fun p : ℝ × ℝ => kswF E (kswScale c₀ E) (p.1, p.2)) = fun p : ℝ × ℝ =>
        p.1 • kswF E (kswScale c₀ E) (1, 0) + p.2 • kswF E (kswScale c₀ E) (0, 1) := by
      funext p; exact ksw_kswF_decomp E _ p.1 p.2
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => kswNodes zeros j + kswF E (kswScale c₀ E) (p.1, p.2)) := by
      rw [show (fun p : ℝ × ℝ => kswNodes zeros j + kswF E (kswScale c₀ E) (p.1, p.2)) =
        fun p => kswNodes zeros j + (p.1 • kswF E (kswScale c₀ E) (1, 0) +
          p.2 • kswF E (kswScale c₀ E) (0, 1)) from by funext p; rw [← ksw_kswF_decomp]]
      exact contDiff_const.add ((contDiff_fst.smul contDiff_const).add
        (contDiff_snd.smul contDiff_const))
    exact hS.contDiff.comp h1
  have hbound : ∀ x' y' : ℝ, |x' - x| ≤ h → |y' - y| ≤ h →
      |iteratedDeriv 4 (fun r' => Real.log ((P ∘ torusChart) (kswNodes zeros j +
        kswF E (kswScale c₀ E) (r', y')))) x'| ≤ 4 * K / t ^ 4 ∧
      |iteratedDeriv 4 (fun s' => Real.log ((P ∘ torusChart) (kswNodes zeros j +
        kswF E (kswScale c₀ E) (x', s')))) y'| ≤ 4 * K / t ^ 4 := by
    intro x' y' hx' hy'
    obtain ⟨hlo', hup'⟩ := ksw_max_near hx' hy'
    set t' := max |x'| |y'| with ht'
    have ht'lo : 3 * t / 4 ≤ t' := by linarith
    have ht'0 : 0 < t' := by linarith
    have ht'1 : t' ≤ 3 / 4 := by linarith
    obtain ⟨b1, b2, -, -⟩ := hS3' E hw hdet j (x', y') ht'0 ht'1
    simp only [hS.pskew_eq] at b1 b2
    exact ⟨b1.trans (ksw_div_pow_le hK.le ht0 ht'lo), b2.trans (ksw_div_pow_le hK.le ht0 ht'lo)⟩
  have hposAt : ∀ x'' y'' : ℝ, |x'' - x| ≤ 3 * h / 2 → |y'' - y| ≤ 3 * h / 2 →
      0 < (P ∘ torusChart) (kswNodes zeros j + kswF E (kswScale c₀ E) (x'', y'')) := by
    intro x'' y'' hx'' hy''
    obtain ⟨hlo', hup'⟩ := ksw_max_near hx'' hy''
    set t'' := max |x''| |y''| with ht''
    have ht''0 : 0 < t'' := by linarith
    have hyl := hlo (x'', y'') t'' ht''
    have hyu := hup (x'', y'') t'' (le_max_left _ _) (le_max_right _ _)
    have hpos' : 0 < ‖kswF E (kswScale c₀ E) (x'', y'')‖ :=
      lt_of_lt_of_le (by positivity) hyl
    have hδ : ‖kswF E (kswScale c₀ E) (x'', y'')‖ ≤ δ4 := by
      refine hyu.trans ?_
      have : 2 * c₀ * Real.sqrt C' * t'' ≤ 2 * c₀ * Real.sqrt C' := by
        have : t'' ≤ 1 := by linarith
        nlinarith [mul_pos (mul_pos two_pos hc₀) (lt_of_lt_of_le one_pos hsC)]
      linarith [min_le_left δ4 1]
    exact lt_of_lt_of_le (by positivity) (hnear j _ hδ)
  have := ksw_cell_log hΦ (x := x) (y := y) (h := h) (M1 := 4 * K / t ^ 4) (M2 := 4 * K / t ^ 4)
    hh (fun x'' hx'' y'' hy'' => hposAt x'' y''
      (abs_le.2 ⟨by linarith [hx''.1], by linarith [hx''.2]⟩)
      (abs_le.2 ⟨by linarith [hy''.1], by linarith [hy''.2]⟩))
    (fun y' hy' x' hx' => (hbound x' y' (abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
      (abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)).1)
    (fun x' hx' y' hy' => (hbound x' y' (abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
      (abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)).2)
  refine this.trans ?_
  rw [show h ^ 4 / 180 * (4 * K / t ^ 4 + 4 * K / t ^ 4) = (2 * K * h ^ 4 / 45) / t ^ 4 by
    field_simp; ring]
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hK.le (pow_nonneg hh.le 4)])
    (by positivity)

end

end TiltedIsing.KSWDraft

