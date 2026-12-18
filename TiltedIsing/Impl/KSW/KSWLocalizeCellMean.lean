-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalizeCell
public import TiltedIsing.Impl.KSW.KSWSliceInt

/-! # KSW Lemma 6.3: integrability of `log P̃` near the node and cell-mean comparison

`kswPrect A` is integrable on the sup-ball of radius `3/4` (`A ∈ kswPDSet`); for locally integrable
`f, g` with `|f − g| ≤ M` on a cell the cell means differ by at most `M`; combining with S4,
`|avg log P_skew − avg log P̃| ≤ K (t + h)` on cells inside `max ≤ 3/4`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set MeasureTheory Metric
open scoped Classical Matrix ContDiff

noncomputable section

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

theorem ksw_kswR_le (a b c x y : ℝ) : kswR a b c x y ≤ 4 * (|a| + |b| + 2 * |c|) := by
  unfold kswR
  have h1 : Real.sin (x / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have h2 : Real.sin (y / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have h3 : |Real.cos ((x + y) / 2) * Real.sin (x / 2) * Real.sin (y / 2)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have a1 := Real.abs_cos_le_one ((x + y) / 2)
    have a2 := Real.abs_sin_le_one (x / 2)
    have a3 := Real.abs_sin_le_one (y / 2)
    have b : |Real.cos ((x + y) / 2)| * |Real.sin (x / 2)| ≤ 1 :=
      (mul_le_mul a1 a2 (abs_nonneg _) zero_le_one).trans (by norm_num)
    exact (mul_le_mul b a3 (abs_nonneg _) zero_le_one).trans (by norm_num)
  have e1 : a * Real.sin (x / 2) ^ 2 ≤ |a| := by
    calc a * Real.sin (x / 2) ^ 2 ≤ |a| * Real.sin (x / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = |a| := mul_one _
  have e2 : b * Real.sin (y / 2) ^ 2 ≤ |b| := by
    calc b * Real.sin (y / 2) ^ 2 ≤ |b| * Real.sin (y / 2) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = |b| := mul_one _
  have e3 : 2 * c * Real.cos ((x + y) / 2) * Real.sin (x / 2) * Real.sin (y / 2) ≤ 2 * |c| := by
    have : 2 * c * Real.cos ((x + y) / 2) * Real.sin (x / 2) * Real.sin (y / 2) =
        2 * c * (Real.cos ((x + y) / 2) * Real.sin (x / 2) * Real.sin (y / 2)) := by ring
    rw [this]
    calc _ ≤ |2 * c * (Real.cos ((x + y) / 2) * Real.sin (x / 2) * Real.sin (y / 2))| :=
          le_abs_self _
      _ = 2 * |c| * |Real.cos ((x + y) / 2) * Real.sin (x / 2) * Real.sin (y / 2)| := by
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * |c| * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * |c| := mul_one _
  linarith

/-- `log P̃` is integrable on the sup-ball of radius `3/4`. -/
theorem ksw_prect_integrableOn {cc B : ℝ} (hcc : 0 < cc) {A : Hessian} (hA : A ∈ kswPDSet cc B) :
    IntegrableOn (fun p : ℝ × ℝ => kswPrect A p.1 p.2) (closedBall (0 : ℝ × ℝ) (3 / 4)) := by
  set F : ℝ × ℝ → ℝ := fun p =>
    kswR (A 0 0) (A 1 1) (A 0 1) (2 * Real.pi * p.1) (2 * Real.pi * p.2) with hF
  have hFc : Continuous F := by simp only [hF, kswR]; fun_prop
  have hfun : (fun p : ℝ × ℝ => kswPrect A p.1 p.2) = fun p => Real.log (F p) := by
    funext p; exact ksw_prect_eq A p.1 p.2
  rw [hfun]
  set l : ℝ := 8 * cc ^ 2 / (9 * max B 1) with hl
  have hl0 : 0 < l := by
    have : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  have hlow : ∀ y : ℝ × ℝ, ‖y‖ ≤ 3 / 4 → l * ‖y‖ ^ 2 ≤ F y := by
    intro y hy
    refine ksw_prect_lower hcc hA (r := y.1) (s := y.2) (t := ‖y‖) ?_ hy
    rw [Prod.norm_def]; rfl
  have hF0 : F 0 = 0 := by simp [hF, kswR]
  obtain ⟨r, hr, hint⟩ := ksw_prod_log_integrableOn_ball (F := F) hFc
    (B0 := 4 * (|A 0 0| + |A 1 1| + 2 * |A 0 1|))
    (fun x => ksw_kswR_le _ _ _ _ _) (x := 0) hF0 hl0 (by norm_num : (0 : ℝ) < 3 / 4)
    (fun y hy => by simpa using hlow y hy)
  set S : Set (ℝ × ℝ) := closedBall (0 : ℝ × ℝ) (3 / 4) ∩ {p | r / 2 ≤ ‖p‖} with hS
  have hSc : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hSint : IntegrableOn (fun p => Real.log (F p)) S := by
    refine ContinuousOn.integrableOn_compact hSc ?_
    intro p hp
    have hp1 : ‖p‖ ≤ 3 / 4 := by simpa using hp.1
    have hp2 : r / 2 ≤ ‖p‖ := hp.2
    have hpn : 0 < ‖p‖ := lt_of_lt_of_le (by positivity) hp2
    have hpos : 0 < F p := lt_of_lt_of_le (by positivity) (hlow p hp1)
    exact (Real.continuousAt_log hpos.ne').comp_continuousWithinAt hFc.continuousWithinAt
  refine (hint.union hSint).mono_set ?_
  intro p hp
  by_cases hpr : ‖p‖ < r
  · exact Or.inl (by simpa using hpr)
  · exact Or.inr ⟨hp, by show r / 2 ≤ ‖p‖; linarith [not_lt.1 hpr]⟩

/-- The cell mean as an integral over the rectangle. -/
theorem ksw_cellAvg2_eq {f : ℝ → ℝ → ℝ} {x y h : ℝ} (hh : 0 < h)
    (hf : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (x - h) (x + h) ×ˢ Icc (y - h) (y + h))) :
    kswCellAvg2 f x y h =
      (1 / (2 * h)) ^ 2 * ∫ p in Icc (x - h) (x + h) ×ˢ Icc (y - h) (y + h), f p.1 p.2 := by
  have hint' : Integrable (fun z : ℝ × ℝ => f z.1 z.2)
      ((volume.restrict (Icc (x - h) (x + h))).prod (volume.restrict (Icc (y - h) (y + h)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hf
  have hfub : ∫ p in Icc (x - h) (x + h) ×ˢ Icc (y - h) (y + h), f p.1 p.2 =
      ∫ x' in x - h..x + h, ∫ y' in y - h..y + h, f x' y' := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint',
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc fun x' _ => ?_
    simp only
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  rw [hfub]
  unfold kswCellAvg2 kswCellAvg1
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Cell means of two integrable functions that differ by at most `M` on the cell differ by at
most `M`. -/
theorem ksw_cellAvg2_sub_le {f g : ℝ → ℝ → ℝ} {x y h M : ℝ} (hh : 0 < h)
    (hf : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc (x - h) (x + h) ×ˢ Icc (y - h) (y + h)))
    (hg : IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc (x - h) (x + h) ×ˢ Icc (y - h) (y + h)))
    (hM : ∀ x' ∈ Icc (x - h) (x + h), ∀ y' ∈ Icc (y - h) (y + h), |f x' y' - g x' y'| ≤ M) :
    |kswCellAvg2 f x y h - kswCellAvg2 g x y h| ≤ M := by
  rw [ksw_cellAvg2_eq hh hf, ksw_cellAvg2_eq hh hg, ← mul_sub, ← integral_sub hf hg]
  have hb : ‖∫ p in Icc (x - h) (x + h) ×ˢ Icc (y - h) (y + h), (f p.1 p.2 - g p.1 p.2)‖ ≤
      M * (volume (Icc (x - h) (x + h) ×ˢ Icc (y - h) (y + h))).toReal := by
    refine norm_setIntegral_le_of_norm_le_const (by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) (by simp)) (fun p hp => ?_)
    rw [Real.norm_eq_abs]; exact hM _ hp.1 _ hp.2
  have hvol : (volume (Icc (x - h) (x + h) ×ˢ Icc (y - h) (y + h))).toReal = (2 * h) ^ 2 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by linarith), ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))]
    ring
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / (2 * h)) ^ 2)]
  rw [Real.norm_eq_abs, hvol] at hb
  calc (1 / (2 * h)) ^ 2 * |∫ p in Icc (x - h) (x + h) ×ˢ Icc (y - h) (y + h),
        (f p.1 p.2 - g p.1 p.2)| ≤ (1 / (2 * h)) ^ 2 * (M * (2 * h) ^ 2) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = M := by field_simp

theorem ksw_kswF_zero (E : PeriodMatrix) (n : ℕ) : kswF E n ((0 : ℝ), (0 : ℝ)) = 0 := by
  funext i; rw [ksw_kswF_apply]; simp

theorem ksw_kswR_zero (a b c : ℝ) : kswR a b c 0 0 = 0 := by simp [kswR]

theorem ksw_prect_zero (A : Hessian) : kswPrect A 0 0 = 0 := by
  rw [ksw_prect_eq]; simp [ksw_kswR_zero]

theorem ksw_pskew_zero (hS : KSWHyp P zeros H) (j : Fin (m + 1)) (E : PeriodMatrix) (n : ℕ) :
    kswPskew P E n (zeros j) ((0 : ℝ), (0 : ℝ)) = 0 := by
  rw [hS.pskew_eq, ksw_kswF_zero, add_zero]
  have : (P ∘ torusChart) (kswNodes zeros j) = 0 := (hS.zero_iff _).2 ⟨j, 0, by funext i; simp [kswLat]⟩
  rw [this, Real.log_zero]

/-- `log P_skew` is integrable on compact sets, for `n` with `c₀ √det / 2 ≤ n`. -/
theorem ksw_pskew_integrableOn (hS : KSWHyp P zeros H) {C : ℝ} (hC : 1 ≤ C) {E : PeriodMatrix}
    (hw : wellShaped C E) {c₀ : ℝ} (hc₀ : 0 < c₀) {n : ℕ}
    (hn : c₀ * Real.sqrt (E.det : ℝ) / 2 ≤ (n : ℝ)) (j : Fin (m + 1)) {S : Set (ℝ × ℝ)}
    (hSc : IsCompact S) :
    IntegrableOn (fun p : ℝ × ℝ => kswPskew P E n (zeros j) p) S := by
  have hsC : 0 < Real.sqrt C := Real.sqrt_pos.2 (by linarith)
  have hloc := hS.log_plane_locallyIntegrable (kswNodes zeros j) (kswF E n (1, 0)) (kswF E n (0, 1))
    (l := c₀ / (4 * Real.sqrt C)) (by positivity) (by
      intro z
      have e : z.1 • kswF E n (1, 0) + z.2 • kswF E n (0, 1) = kswF E n z := by
        rw [← ksw_kswF_decomp]
      rw [e]
      have := ksw_kswF_lower hC hw hc₀ hn (v := z) (t := ‖z‖) (by rw [Prod.norm_def]; rfl)
      calc c₀ / (4 * Real.sqrt C) * ‖z‖ = c₀ * ‖z‖ / (4 * Real.sqrt C) := by ring
        _ ≤ _ := this)
  have := hloc.integrableOn_isCompact hSc
  refine this.congr_fun (fun p _ => ?_) hSc.measurableSet
  simp only
  rw [hS.pskew_eq, ← ksw_kswF_decomp E n p.1 p.2]

/-- Cell-mean comparison through the node: `|avg log P_skew − avg log P̃| ≤ K (t + h)` for cells
inside `max ≤ 3/4`. -/
theorem ksw_cellmean_compare (hS : KSWHyp P zeros H) (C : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₁ → ∃ K D : ℝ, 0 < K ∧ 0 < D ∧
      ∀ E : PeriodMatrix, wellShaped C E → D ≤ (E.det : ℝ) → ∀ (j : Fin (m + 1)) (x y h : ℝ),
        0 < h → max |x| |y| + h ≤ 3 / 4 →
          |kswCellAvg2 (fun r s => kswPskew P E (kswScale c₀ E) (zeros j) (r, s)) x y h -
              kswCellAvg2 (kswPrect (((kswScale c₀ E : ℕ) : ℝ) ^ 2 • transformed E (H j))) x y h| ≤
            K * (max |x| |y| + h) := by
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  obtain ⟨c₁, hc₁, hT⟩ := ksw_loc_taylor hS C
  obtain ⟨cH, BH, hcH, hBH, hA⟩ := ksw_A_mem hS C'
  refine ⟨min c₁ 1, lt_min hc₁ one_pos, fun c₀ hc₀ hc₀₁ => ?_⟩
  have hc₀a : c₀ ≤ c₁ := hc₀₁.trans (min_le_left _ _)
  have hc₀1 : c₀ ≤ 1 := hc₀₁.trans (min_le_right _ _)
  obtain ⟨K, D, hK, hD, hT'⟩ := hT c₀ hc₀ hc₀a
  refine ⟨K, max D (4 / c₀ ^ 2), hK, lt_of_lt_of_le hD (le_max_left _ _),
    fun E hw hdet0 j x y h hh hxy => ?_⟩
  have hdet : D ≤ (E.det : ℝ) := (le_max_left _ _).trans hdet0
  have hD' : 4 / c₀ ^ 2 ≤ (E.det : ℝ) := (le_max_right _ _).trans hdet0
  have hw' : wellShaped C' E := kswWellShaped_mono (le_max_left _ _) hw
  obtain ⟨h2, hn1, hn2⟩ := ksw_scale_bounds hc₀ hD'
  have hcc : 0 < c₀ ^ 2 * cH / 4 := by positivity
  have hAm := hA c₀ hc₀ hc₀1 E hw' hD' j
  set t := max |x| |y| with htdef
  have ht0 : 0 ≤ t := (abs_nonneg _).trans (le_max_left _ _)
  have hcell : Icc (x - h) (x + h) ×ˢ Icc (y - h) (y + h) ⊆ closedBall (0 : ℝ × ℝ) (3 / 4) := by
    intro p hp
    obtain ⟨hlo, hup⟩ := ksw_max_near (x := x) (y := y) (x' := p.1) (y' := p.2) (a := h)
      (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
      (abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    linarith
  have hfi := ksw_pskew_integrableOn hS hC1 hw' hc₀ hn2 j
    ((isCompact_Icc (a := x - h) (b := x + h)).prod (isCompact_Icc (a := y - h) (b := y + h)))
  have hgi := (ksw_prect_integrableOn hcc hAm).mono_set hcell
  refine ksw_cellAvg2_sub_le hh hfi hgi ?_
  intro x' hx' y' hy'
  obtain ⟨hlo, hup⟩ := ksw_max_near (x := x) (y := y) (x' := x') (y' := y') (a := h)
    (abs_le.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
    (abs_le.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)
  by_cases h0 : max |x'| |y'| = 0
  · have hx0 : x' = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ le_max_left _ _) (abs_nonneg _))
    have hy0 : y' = 0 := abs_eq_zero.1 (le_antisymm (h0 ▸ le_max_right _ _) (abs_nonneg _))
    subst hx0 hy0
    simp only [ksw_pskew_zero hS, ksw_prect_zero, sub_zero, abs_zero]
    positivity
  · have hpos : 0 < max |x'| |y'| := lt_of_le_of_ne ((abs_nonneg _).trans (le_max_left _ _))
      (Ne.symm h0)
    have := hT' E hw hdet j (x', y') hpos (by linarith)
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hK.le

end

end TiltedIsing.KSWDraft

