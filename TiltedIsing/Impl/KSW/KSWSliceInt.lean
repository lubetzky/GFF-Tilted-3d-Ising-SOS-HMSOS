-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWNodeExtra

/-! # KSW slice log-integrability

`log (P ∘ torusChart)` restricted to an arbitrary affine line (or plane) of the chart is locally
integrable; this discharges the hypotheses `hI2`, `hK` of `ksw_sum_cellAvg2_periodic`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Filter MeasureTheory Asymptotics Metric Set
open scoped Classical Topology ContDiff

noncomputable section

/-- One-dimensional logarithmic integrability: a continuous, bounded, nonnegative `φ` with a
quadratic lower bound at each zero has `log φ` interval integrable. -/
theorem ksw_log_intervalIntegrable_1d {φ : ℝ → ℝ} (hc : Continuous φ) (hnn : ∀ t, 0 ≤ φ t)
    {B0 : ℝ} (hB0 : ∀ t, φ t ≤ B0)
    (hnode : ∀ t, φ t = 0 → ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ u : ℝ, |u| ≤ δ → c * u ^ 2 ≤ φ (t + u)) (α β : ℝ) :
    IntervalIntegrable (fun t => Real.log (φ t)) volume α β := by
  have hloc : LocallyIntegrable (fun t => Real.log (φ t)) volume := by
    intro t
    by_cases ht : φ t = 0
    · obtain ⟨c, hc0, δ, hδ, hlow⟩ := hnode t ht
      set r : ℝ := min δ 1 with hr
      have hrpos : 0 < r := lt_min hδ one_pos
      set Bm : ℝ := max B0 1 with hBm
      set L : ℝ := |Real.log c| + |Real.log Bm| with hL
      have hL0 : 0 ≤ L := by positivity
      have key : ∀ u ∈ Ioc (-r) r,
          ‖Real.log (φ (t + u))‖ ≤ L + 2 * ‖Real.log u‖ := by
        intro u hu
        by_cases hu0 : u = 0
        · subst hu0; simp [ht]; positivity
        have hup : 0 < |u| := abs_pos.2 hu0
        have hu1 : |u| ≤ 1 := (abs_le.2 ⟨hu.1.le, hu.2⟩).trans (min_le_right _ _)
        have huδ : |u| ≤ δ := (abs_le.2 ⟨hu.1.le, hu.2⟩).trans (min_le_left _ _)
        have hlow' := hlow u huδ
        have hFpos : 0 < φ (t + u) := lt_of_lt_of_le (by positivity) hlow'
        have hup' : Real.log (φ (t + u)) ≤ |Real.log Bm| := by
          calc Real.log (φ (t + u)) ≤ Real.log Bm :=
                Real.log_le_log hFpos ((hB0 _).trans (le_max_left _ _))
            _ ≤ _ := le_abs_self _
        have hlo : -(|Real.log c| + 2 * |Real.log u|) ≤ Real.log (φ (t + u)) := by
          have h1 : Real.log (c * u ^ 2) ≤ Real.log (φ (t + u)) :=
            Real.log_le_log (by positivity) hlow'
          rw [Real.log_mul hc0.ne' (by positivity), Real.log_pow] at h1
          have := neg_abs_le (Real.log c)
          have := neg_abs_le (Real.log u)
          push_cast at h1
          have h2 : Real.log |u| = Real.log u := Real.log_abs u
          linarith [h2]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
        constructor
        · linarith [abs_nonneg (Real.log Bm), abs_nonneg (Real.log c), abs_nonneg (Real.log u)]
        · linarith [abs_nonneg (Real.log c), abs_nonneg (Real.log u)]
      have hD : IntervalIntegrable (fun u : ℝ => L + 2 * ‖Real.log u‖) volume (-r) r := by
        refine intervalIntegrable_const.add ?_
        exact ((intervalIntegral.intervalIntegrable_log' (a := -r) (b := r)).norm).const_mul 2
      have hmeas : AEStronglyMeasurable (fun u => Real.log (φ (t + u))) volume :=
        (Real.measurable_log.comp (hc.measurable.comp (measurable_const_add t))).aestronglyMeasurable
      have h1 : IntervalIntegrable (fun u => Real.log (φ (t + u))) volume (-r) r := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at hD
        refine Integrable.mono' hD hmeas.restrict ?_
        exact ae_restrict_of_forall_mem measurableSet_Ioc key
      have h2 := h1.comp_add_left (-t)
      have e : (fun x : ℝ => Real.log (φ (t + (-t + x)))) = fun x => Real.log (φ x) := by
        funext x; simp
      rw [e] at h2
      have e1 : -r - -t = t - r := by ring
      have e2 : r - -t = t + r := by ring
      rw [e1, e2] at h2
      exact ⟨Ioo (t - r) (t + r), Ioo_mem_nhds (by linarith) (by linarith),
        h2.1.mono_set Ioo_subset_Ioc_self⟩
    · have hpos : 0 < φ t := lt_of_le_of_ne (hnn t) (Ne.symm ht)
      have hnb : {z | 0 < φ z} ∈ 𝓝 t := hc.continuousAt.eventually (lt_mem_nhds hpos)
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hnb
      refine ⟨closedBall t (r / 2), closedBall_mem_nhds t (by positivity), ?_⟩
      refine ContinuousOn.integrableOn_compact (isCompact_closedBall t (r / 2)) ?_
      intro z hz
      have hz' : z ∈ ball t r := by
        have := mem_closedBall.1 hz
        rw [mem_ball]; linarith
      exact (Real.continuousAt_log (ne_of_gt (hsub hz'))).comp_continuousWithinAt
        hc.continuousWithinAt
  have := hloc.integrableOn_isCompact (isCompact_uIcc (a := α) (b := β))
  exact (intervalIntegrable_iff.2 (this.mono_set uIoc_subset_uIcc))

/-! ### Two-dimensional logarithmic integrability (for `ℝ × ℝ`) -/

theorem ksw_prod_log_integrableOn_ball {F : (ℝ × ℝ) → ℝ} (hc : Continuous F) {B0 : ℝ}
    (hB0 : ∀ x, F x ≤ B0) {x : ℝ × ℝ} (hx0 : F x = 0) {c δ : ℝ} (hcpos : 0 < c)
    (hδ : 0 < δ) (hlow : ∀ y : ℝ × ℝ, ‖y‖ ≤ δ → c * ‖y‖ ^ 2 ≤ F (x + y)) :
    ∃ r : ℝ, 0 < r ∧ IntegrableOn (fun z => Real.log (F z)) (ball x r) := by
  set r : ℝ := min δ 1 with hr
  have hrpos : 0 < r := lt_min hδ one_pos
  refine ⟨r, hrpos, ?_⟩
  set Bm : ℝ := max B0 1 with hBm
  set L : ℝ := |Real.log c| + |Real.log Bm| with hL
  have key : ∀ y ∈ ball (0 : ℝ × ℝ) r,
      ‖Real.log (F (x + y))‖ ≤ (L + 2) * ‖y‖ ^ (-(1 : ℝ)) := by
    intro y hy
    have hyr : ‖y‖ < r := by simpa using hy
    by_cases hy0 : y = 0
    · subst hy0
      simp [hx0]
    have hyp : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hy1 : ‖y‖ ≤ 1 := (hyr.trans_le (min_le_right _ _)).le
    have hyδ : ‖y‖ ≤ δ := (hyr.trans_le (min_le_left _ _)).le
    have hlow' := hlow y hyδ
    have hFpos : 0 < F (x + y) := lt_of_lt_of_le (by positivity) hlow'
    have hup : Real.log (F (x + y)) ≤ |Real.log Bm| := by
      calc Real.log (F (x + y)) ≤ Real.log Bm :=
            Real.log_le_log hFpos ((hB0 _).trans (le_max_left _ _))
        _ ≤ _ := le_abs_self _
    have hlo : -(|Real.log c| + 2 * |Real.log ‖y‖|) ≤ Real.log (F (x + y)) := by
      have h1 : Real.log (c * ‖y‖ ^ 2) ≤ Real.log (F (x + y)) :=
        Real.log_le_log (by positivity) hlow'
      rw [Real.log_mul hcpos.ne' (by positivity), Real.log_pow] at h1
      have := neg_abs_le (Real.log c)
      have := neg_abs_le (Real.log ‖y‖)
      push_cast at h1
      linarith
    have habs : |Real.log (F (x + y))| ≤ |Real.log c| + |Real.log Bm| + 2 * |Real.log ‖y‖| := by
      rw [abs_le]
      constructor
      · linarith [abs_nonneg (Real.log Bm)]
      · linarith [abs_nonneg (Real.log c), abs_nonneg (Real.log ‖y‖)]
    have hinv : 1 ≤ ‖y‖⁻¹ := (one_le_inv₀ hyp).2 hy1
    have hlg := ksw_abs_log_le_inv hyp hy1
    rw [Real.rpow_neg_one, Real.norm_eq_abs]
    have hL0 : 0 ≤ L := by positivity
    nlinarith [abs_nonneg (Real.log ‖y‖)]
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  have hmeas : AEStronglyMeasurable (fun y => Real.log (F (x + y))) volume :=
    (Real.measurable_log.comp (hc.measurable.comp (measurable_const_add x))).aestronglyMeasurable
  have h1 := integrableOn_ball_of_norm_le_rpow (μ := volume) (E := ℝ × ℝ)
    (by rw [hfin]; norm_num) (f := fun y => Real.log (F (x + y))) (C := L + 2) (α := 1) (r := r)
    (by rw [hfin]; norm_num) (ae_restrict_of_forall_mem measurableSet_ball key) hmeas
  have hmp := measurePreserving_add_left (volume : Measure (ℝ × ℝ)) x
  have hemb := measurableEmbedding_addLeft x
  rw [← hmp.integrableOn_comp_preimage hemb (f := fun z => Real.log (F z)) (s := ball x r)]
  refine h1.congr_set_ae ?_
  have : (fun y => x + y) ⁻¹' ball x r = ball 0 r := by
    ext y; simp [dist_eq_norm]
  rw [this]

theorem ksw_prod_log_locallyIntegrable {F : (ℝ × ℝ) → ℝ} (hc : Continuous F) (hnn : ∀ x, 0 ≤ F x)
    {B0 : ℝ} (hB0 : ∀ x, F x ≤ B0)
    (hnode : ∀ x, F x = 0 → ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ × ℝ, ‖y‖ ≤ δ → c * ‖y‖ ^ 2 ≤ F (x + y)) :
    LocallyIntegrable (fun x => Real.log (F x)) volume := by
  intro x
  by_cases hx : F x = 0
  · obtain ⟨c, hc0, δ, hδ, hlow⟩ := hnode x hx
    obtain ⟨r, hr, hint⟩ := ksw_prod_log_integrableOn_ball hc hB0 hx hc0 hδ hlow
    exact ⟨ball x r, ball_mem_nhds x hr, hint⟩
  · have hpos : 0 < F x := lt_of_le_of_ne (hnn x) (Ne.symm hx)
    have hnb : {z | 0 < F z} ∈ 𝓝 x := hc.continuousAt.eventually (lt_mem_nhds hpos)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hnb
    refine ⟨closedBall x (r / 2), closedBall_mem_nhds x (by positivity), ?_⟩
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall x (r / 2)) ?_
    intro z hz
    have hz' : z ∈ ball x r := by
      have := mem_closedBall.1 hz
      rw [mem_ball]; linarith
    exact (Real.continuousAt_log (ne_of_gt (hsub hz'))).comp_continuousWithinAt
      hc.continuousWithinAt

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

/-- Quadratic lower bound along a direction `w` at a zero reached from `a`:
if `F(a + w₀) = 0` then `F(a + w₀ + w) ≥ c ‖w‖²` for `‖w‖ ≤ δ`. -/
theorem KSWHyp.zero_lower (h : KSWHyp P zeros H) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ q w : I2 → ℝ, (P ∘ torusChart) q = 0 → ‖w‖ ≤ δ →
      c * ‖w‖ ^ 2 ≤ (P ∘ torusChart) (q + w) := by
  obtain ⟨c, hc, δ, hδ, hb⟩ := h.near_lower
  refine ⟨c, hc, δ, hδ, fun q w hq hw => ?_⟩
  obtain ⟨j, k, rfl⟩ := (h.zero_iff q).1 hq
  have := hb j w hw
  rwa [add_assoc, add_comm (kswLat k) w, ← add_assoc, ksw_chart_periodic] at *

theorem KSWHyp.bdd (h : KSWHyp P zeros H) : ∃ B : ℝ, ∀ x, (P ∘ torusChart) x ≤ B := by
  obtain ⟨B, hB⟩ := ksw_periodic_bdd h.continuous (ksw_chart_periodic P)
  exact ⟨B, fun x => (le_abs_self _).trans (by simpa using hB x)⟩

/-- `log P` is interval integrable along every non-degenerate line of the chart (discharges `hI2`
of `ksw_sum_cellAvg2_periodic`). -/
theorem KSWHyp.log_slice_intervalIntegrable (h : KSWHyp P zeros H) (a v : I2 → ℝ) (hv : v ≠ 0)
    (α β : ℝ) :
    IntervalIntegrable (fun s : ℝ => Real.log ((P ∘ torusChart) (a + s • v))) volume α β := by
  obtain ⟨c, hc, δ, hδ, hb⟩ := h.zero_lower
  obtain ⟨B0, hB0⟩ := h.bdd
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hcont : Continuous fun s : ℝ => (P ∘ torusChart) (a + s • v) :=
    h.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  refine ksw_log_intervalIntegrable_1d hcont (fun t => h.nonneg _) (fun t => hB0 _) ?_ α β
  intro t ht
  refine ⟨c * ‖v‖ ^ 2, by positivity, δ / ‖v‖, by positivity, fun u hu => ?_⟩
  have hw : ‖u • v‖ ≤ δ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |u| * ‖v‖ ≤ δ / ‖v‖ * ‖v‖ := by gcongr
      _ = δ := by field_simp
  have := hb (a + t • v) (u • v) ht hw
  have e : a + t • v + u • v = a + (t + u) • v := by rw [add_smul, add_assoc]
  rw [e, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at this
  linarith

/-- `log P` is locally integrable on the affine plane `a + ℝu + ℝv` of the chart, when `u, v`
are uniformly independent (`λ ‖z‖ ≤ ‖z₁ u + z₂ v‖`). -/
theorem KSWHyp.log_plane_locallyIntegrable (h : KSWHyp P zeros H) (a u v : I2 → ℝ) {l : ℝ}
    (hl : 0 < l) (hlow : ∀ z : ℝ × ℝ, l * ‖z‖ ≤ ‖z.1 • u + z.2 • v‖) :
    LocallyIntegrable (fun z : ℝ × ℝ => Real.log ((P ∘ torusChart) (a + (z.1 • u + z.2 • v))))
      volume := by
  obtain ⟨c, hc, δ, hδ, hb⟩ := h.zero_lower
  obtain ⟨B0, hB0⟩ := h.bdd
  set Λ : ℝ := ‖u‖ + ‖v‖ + 1 with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have hup : ∀ z : ℝ × ℝ, ‖z.1 • u + z.2 • v‖ ≤ Λ * ‖z‖ := by
    intro z
    have h1 : |z.1| ≤ ‖z‖ := by simpa using norm_fst_le z
    have h2 : |z.2| ≤ ‖z‖ := by simpa using norm_snd_le z
    calc ‖z.1 • u + z.2 • v‖ ≤ ‖z.1 • u‖ + ‖z.2 • v‖ := norm_add_le _ _
      _ = |z.1| * ‖u‖ + |z.2| * ‖v‖ := by simp [norm_smul]
      _ ≤ ‖z‖ * ‖u‖ + ‖z‖ * ‖v‖ := by gcongr
      _ ≤ _ := by rw [hΛ]; nlinarith [norm_nonneg z, norm_nonneg u, norm_nonneg v]
  have hcont : Continuous fun z : ℝ × ℝ => (P ∘ torusChart) (a + (z.1 • u + z.2 • v)) :=
    h.continuous.comp (continuous_const.add
      ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)))
  refine ksw_prod_log_locallyIntegrable hcont (fun z => h.nonneg _) (fun z => hB0 _) ?_
  intro z0 hz0
  refine ⟨c * l ^ 2, by positivity, δ / Λ, by positivity, fun y hy => ?_⟩
  have hw : ‖y.1 • u + y.2 • v‖ ≤ δ := by
    calc _ ≤ Λ * ‖y‖ := hup y
      _ ≤ Λ * (δ / Λ) := by gcongr
      _ = δ := by field_simp
  have := hb (a + (z0.1 • u + z0.2 • v)) (y.1 • u + y.2 • v) hz0 hw
  have e : a + (z0.1 • u + z0.2 • v) + (y.1 • u + y.2 • v) =
      a + ((z0 + y).1 • u + (z0 + y).2 • v) := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  rw [e] at this
  have h3 : (l * ‖y‖) ^ 2 ≤ ‖y.1 • u + y.2 • v‖ ^ 2 := by
    gcongr; exact hlow y
  calc c * l ^ 2 * ‖y‖ ^ 2 = c * (l * ‖y‖) ^ 2 := by ring
    _ ≤ c * ‖y.1 • u + y.2 • v‖ ^ 2 := by gcongr
    _ ≤ _ := this

/-- Fubini step: the iterated integral of a locally integrable function of two variables is
interval integrable in the outer variable (discharges `hK` of `ksw_sum_cellAvg2_periodic`). -/
theorem ksw_inner_intervalIntegrable {g : ℝ → ℝ → ℝ}
    (hg : LocallyIntegrable (fun z : ℝ × ℝ => g z.1 z.2) volume) (c d α β : ℝ) :
    IntervalIntegrable (fun x => ∫ v in c..d, g x v) volume α β := by
  have key : ∀ c d α β : ℝ, c ≤ d → α ≤ β →
      IntervalIntegrable (fun x => ∫ v in c..d, g x v) volume α β := by
    intro c d α β hcd hαβ
    have hint := hg.integrableOn_isCompact ((isCompact_Icc (a := α) (b := β)).prod
      (isCompact_Icc (a := c) (b := d)))
    have hint' : Integrable (fun z : ℝ × ℝ => g z.1 z.2)
        ((volume.restrict (Icc α β)).prod (volume.restrict (Icc c d))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hint
    have h1 := hint'.integral_prod_left
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ]
    have h2 : IntegrableOn (fun x => ∫ y in Icc c d, g x y) (Icc α β) volume := h1
    refine (h2.mono_set Ioc_subset_Icc_self).congr_fun (fun x _ => ?_) measurableSet_Ioc
    simp only
    rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  have hsw : ∀ c d : ℝ, ∀ α β : ℝ, α ≤ β →
      IntervalIntegrable (fun x => ∫ v in c..d, g x v) volume α β := by
    intro c d α β hαβ
    rcases le_total c d with hcd | hcd
    · exact key c d α β hcd hαβ
    · have := (key d c α β hcd hαβ).neg
      refine this.congr (fun x _ => ?_)
      simp [intervalIntegral.integral_symm d c]
  rcases le_total α β with hαβ | hαβ
  · exact hsw c d α β hαβ
  · exact (hsw c d β α hαβ).symm

end

end TiltedIsing.KSWDraft

