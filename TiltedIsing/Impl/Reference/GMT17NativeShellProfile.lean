-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredShellInstanceCutoff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TiltedIsing.External.Defs.GMT17NativeShellBump
public import TiltedIsing.External.Defs.GMT17NativeShellClip
public import TiltedIsing.External.Defs.GMT17NativeShellCdf
public import TiltedIsing.External.Defs.GMT17NativeShellTheta
public import TiltedIsing.External.Defs.GMT17NativeShellWidth
public import TiltedIsing.External.Defs.GMT17NativeShellCutoff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # GMT17 Appendix C on the central momentum chart

(C.3) periodizes the central radial bump. For the inner bands, (2.35)–(2.37)
dilate its central lift before restricting to the momentum cell. We use
`ε = π/6`, so the plateau radius is `π/3` and the outer radius is `2π/3`.
Shell zero below denotes the radial continuation of the inner chart.
-/

@[expose] public section
namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG MeasureTheory

private theorem bump_continuous : Continuous bump := by
  unfold bump
  fun_prop

private theorem bump_nonneg (t : ℝ) : 0 ≤ bump t := expNegInvGlue.nonneg _

private theorem bump_pos {t : ℝ} (ht : |t| < 1) : 0 < bump t := by
  apply expNegInvGlue.pos_of_pos
  have hs : t ^ 2 < (1 : ℝ) ^ 2 := sq_lt_sq.mpr (by simpa using ht)
  nlinarith

private theorem bumpIntegral_pos {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    0 < ∫ t in a..b, bump t := by
  refine intervalIntegral.integral_pos hab bump_continuous.continuousOn
    (fun t _ => bump_nonneg t) ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  exact bump_pos (abs_lt.mpr ⟨by linarith, by linarith⟩)

private theorem bumpMass_pos : 0 < ∫ t in (-1 : ℝ)..1, bump t :=
  bumpIntegral_pos le_rfl le_rfl (by norm_num)

private theorem clip_bounds (x : ℝ) : -1 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_max_left .., max_le (by norm_num) (min_le_left ..)⟩

theorem cdf_mono : Monotone cdf := by
  intro x y hxy
  have hclip : clip x ≤ clip y := max_le_max le_rfl (min_le_min_left 1 hxy)
  unfold cdf
  apply div_le_div_of_nonneg_right _ bumpMass_pos.le
  exact intervalIntegral.integral_mono_interval le_rfl (clip_bounds x).1 hclip
    (Filter.Eventually.of_forall bump_nonneg) (bump_continuous.intervalIntegrable ..)

theorem cdf_zero {x : ℝ} (hx : x ≤ -1) : cdf x = 0 := by
  have hc : clip x = -1 := by unfold clip; rw [max_eq_left (min_le_right 1 x |>.trans hx)]
  simp [cdf, hc]

theorem cdf_one {x : ℝ} (hx : 1 ≤ x) : cdf x = 1 := by
  have hc : clip x = 1 := by unfold clip; rw [min_eq_left hx, max_eq_right (by norm_num)]
  simp [cdf, hc, bumpMass_pos.ne']

theorem cdf_eq_one_iff (x : ℝ) : cdf x = 1 ↔ 1 ≤ x := by
  refine ⟨fun h => le_of_not_gt fun hx => ?_, cdf_one⟩
  have hc : clip x < 1 := max_lt (by norm_num) ((min_le_right 1 x).trans_lt hx)
  have hpos := bumpIntegral_pos (clip_bounds x).1 le_rfl hc
  have hsum := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (bump_continuous.intervalIntegrable (-1) (clip x))
    (bump_continuous.intervalIntegrable (clip x) 1)
  have heq := (div_eq_one_iff_eq bumpMass_pos.ne').mp h
  linarith

theorem cdf_range (x : ℝ) : 0 ≤ cdf x ∧ cdf x ≤ 1 := by
  constructor
  · rw [← cdf_zero (x := min x (-1)) (min_le_right ..)]
    exact cdf_mono (min_le_left ..)
  · rw [← cdf_one (x := max x 1) (le_max_right ..)]
    exact cdf_mono (le_max_left ..)

theorem cdf_reflect (x : ℝ) : cdf x + cdf (-x) = 1 := by
  have hc : clip (-x) = -clip x := by
    rcases le_or_gt x (-1) with hx | hx
    · unfold clip
      rw [min_eq_left (show (1 : ℝ) ≤ -x by linarith), max_eq_right (by norm_num),
        max_eq_left ((min_le_right 1 x).trans hx)]
      norm_num
    · rcases le_or_gt 1 x with hy | hy
      · unfold clip
        rw [max_eq_left ((min_le_right 1 (-x)).trans (by linarith)), min_eq_left hy,
          max_eq_right (by norm_num)]
      · unfold clip
        rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right hy.le,
          max_eq_right hx.le]
  have hchange : (∫ t in (-1 : ℝ)..clip (-x), bump t) =
      ∫ t in clip x..1, bump t := by
    calc
      _ = ∫ t in (-1 : ℝ)..clip (-x), bump (-t) := by
        congr with t
        simp [bump]
      _ = _ := by rw [intervalIntegral.integral_comp_neg, hc, neg_neg, neg_neg]
  unfold cdf
  rw [hchange, ← add_div, intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (bump_continuous.intervalIntegrable ..) (bump_continuous.intervalIntegrable ..),
    div_self bumpMass_pos.ne']

/-- The central lift of (C.3) on the Euclidean momentum plane. -/
noncomputable def profile (ε : ℝ) (p : ℝ × ℝ) : ℝ := theta ε (momentumNorm p)

/-- The periodized cutoff (C.3) on representatives of the momentum torus. -/
noncomputable def torusCutoff (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' n : ℤ × ℤ, profile ε
    (p + (2 * Real.pi * (n.1 : ℝ), 2 * Real.pi * (n.2 : ℝ)))

theorem profile_radial (ε : ℝ) {p q : ℝ × ℝ} (h : momentumNorm p = momentumNorm q) :
    profile ε p = profile ε q := by simp only [profile, h]

theorem theta_of_nonneg {ε x : ℝ} (hε : 0 < ε) (hεmax : ε ≤ Real.pi / 2) (hx : 0 ≤ x) :
    theta ε x = cdf ((Real.pi / 2 - x) / ε) := by
  unfold theta
  rw [cdf_one ((le_div_iff₀ hε).mpr (by linarith)), one_mul, neg_add_eq_sub]

theorem theta_one_iff {ε x : ℝ} (hε : 0 < ε) (hεmax : ε ≤ Real.pi / 2) (hx : 0 ≤ x) :
    theta ε x = 1 ↔ x ≤ Real.pi / 2 - ε := by
  rw [theta_of_nonneg hε hεmax hx, cdf_eq_one_iff, le_div_iff₀ hε]
  constructor <;> intro h <;> linarith

theorem theta_zero {ε x : ℝ} (hε : 0 < ε) (hεmax : ε ≤ Real.pi / 2)
    (hx : Real.pi / 2 + ε ≤ x) : theta ε x = 0 := by
  rw [theta_of_nonneg hε hεmax (by linarith [Real.pi_pos])]
  exact cdf_zero ((div_le_iff₀ hε).mpr (by linarith))

theorem theta_reflect {ε t : ℝ} (hε : 0 < ε) (hεmax : ε ≤ Real.pi / 2)
    (ht : |t| ≤ Real.pi / 2) :
    theta ε (Real.pi / 2 + t) + theta ε (Real.pi / 2 - t) = 1 := by
  rw [theta_of_nonneg hε hεmax (by linarith [(abs_le.mp ht).1]),
    theta_of_nonneg hε hεmax (by linarith [(abs_le.mp ht).2])]
  have hplus : (Real.pi / 2 - (Real.pi / 2 + t)) / ε = -(t / ε) := by ring
  have hminus : (Real.pi / 2 - (Real.pi / 2 - t)) / ε = t / ε := by ring
  rw [hplus, hminus, add_comm, cdf_reflect]

theorem theta_middle {ε : ℝ} (hε : 0 < ε) (hεmax : ε ≤ Real.pi / 2) :
    theta ε (Real.pi / 2) = 1 / 2 := by
  have h := theta_reflect hε hεmax (t := 0) (by rw [abs_zero]; positivity)
  simp only [add_zero, sub_zero] at h
  linarith

private theorem abs_le_momentumNorm (p : ℝ × ℝ) :
    |p.1| ≤ momentumNorm p ∧ |p.2| ≤ momentumNorm p := by
  rw [← Real.sqrt_sq_eq_abs p.1, ← Real.sqrt_sq_eq_abs p.2]
  exact ⟨Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.2]),
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg p.1])⟩

private theorem abs_shift_ge_pi {x : ℝ} (hx : |x| ≤ Real.pi) {n : ℤ} (hn : n ≠ 0) :
    Real.pi ≤ |x + 2 * Real.pi * (n : ℝ)| := by
  obtain hn | hn : n ≤ -1 ∨ 1 ≤ n := by omega
  · have h : (n : ℝ) ≤ -1 := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)
    exact le_trans (by linarith [(abs_le.mp hx).2]) (neg_le_abs _)
  · have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * Real.pi by positivity)
    exact le_trans (by linarith [(abs_le.mp hx).1]) (le_abs_self _)

theorem torusCutoff_eq_profile {ε : ℝ} (hε : 0 < ε) (hεmax : ε ≤ Real.pi / 2)
    (p : ℝ × ℝ) (h₁ : |p.1| ≤ Real.pi) (h₂ : |p.2| ≤ Real.pi) :
    torusCutoff ε p = profile ε p := by
  unfold torusCutoff
  rw [tsum_eq_single (0 : ℤ × ℤ)]
  · have hzero : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    simp [hzero]
  · intro n hn
    let q := p + (2 * Real.pi * (n.1 : ℝ), 2 * Real.pi * (n.2 : ℝ))
    have hq : Real.pi ≤ momentumNorm q := by
      by_cases hn₁ : n.1 = 0
      · have hn₂ : n.2 ≠ 0 := fun h => hn (Prod.ext hn₁ h)
        exact (abs_shift_ge_pi h₂ hn₂).trans (abs_le_momentumNorm q).2
      · exact (abs_shift_ge_pi h₁ hn₁).trans (abs_le_momentumNorm q).1
    exact theta_zero hε hεmax (by linarith)

theorem width_pos : 0 < width := by unfold width; positivity

theorem width_le_half_pi : width ≤ Real.pi / 2 := by unfold width; linarith [Real.pi_pos]

/-- The common inner band `f_h=χ_h-χ_{h-1}`. -/
noncomputable def shell (J : ℕ) (p : ℝ × ℝ) : ℝ := cutoff J p - cutoff (J + 1) p

/-- The dyadic radius in native momentum units, up to fixed constants. -/
noncomputable def radius (J : ℕ) : ℝ := ((2 : ℝ) ^ J)⁻¹

theorem cutoff_range (J : ℕ) (p : ℝ × ℝ) :
    0 ≤ cutoff J p ∧ cutoff J p ≤ 1 := by
  unfold cutoff
  rw [theta_of_nonneg width_pos width_le_half_pi (mul_nonneg (by positivity) (momentumNorm_nonneg p))]
  exact cdf_range _

/-- The next low-pass cutoff is supported on the current plateau, as used in (6.45). -/
theorem cutoff_mul_next (J : ℕ) (p : ℝ × ℝ) :
    cutoff J p * cutoff (J + 1) p = cutoff (J + 1) p := by
  by_cases h : (2 : ℝ) ^ J * momentumNorm p ≤ Real.pi / 2 - width
  · have h₁ : cutoff J p = 1 :=
      (theta_one_iff width_pos width_le_half_pi
        (mul_nonneg (by positivity) (momentumNorm_nonneg p))).mpr h
    rw [h₁, one_mul]
  · have h₂ : cutoff (J + 1) p = 0 := by
      unfold cutoff
      apply theta_zero width_pos width_le_half_pi
      rw [pow_succ]
      unfold width at *
      have hgt := lt_of_not_ge h
      linarith only [hgt]
    rw [h₂, mul_zero]

theorem shell_annulus {J : ℕ} {p : ℝ × ℝ} (hf : shell J p ≠ 0) :
    (Real.pi / 6) * radius J < momentumNorm p ∧
      momentumNorm p < (2 * Real.pi / 3) * radius J := by
  have hs : 0 < (2 : ℝ) ^ J := by positivity
  have hp := momentumNorm_nonneg p
  unfold shell cutoff at hf
  rw [pow_succ] at hf
  constructor
  · by_contra! h
    have h' := (le_div_iff₀ hs).mp (show momentumNorm p ≤ (Real.pi / 6) / 2 ^ J by
      simpa only [radius, div_eq_mul_inv] using h)
    have h₁ := (theta_one_iff width_pos width_le_half_pi (mul_nonneg hs.le hp)).mpr
      (show 2 ^ J * momentumNorm p ≤ Real.pi / 2 - width by unfold width; nlinarith)
    have h₂ := (theta_one_iff width_pos width_le_half_pi
      (show 0 ≤ (2 : ℝ) ^ J * 2 * momentumNorm p by positivity)).mpr
      (show 2 ^ J * 2 * momentumNorm p ≤ Real.pi / 2 - width by unfold width; nlinarith)
    exact hf (by rw [h₁, h₂, sub_self])
  · by_contra! h
    have h' := (div_le_iff₀ hs).mp (show (2 * Real.pi / 3) / 2 ^ J ≤ momentumNorm p by
      simpa only [radius, div_eq_mul_inv] using h)
    have h₁ := theta_zero width_pos width_le_half_pi
      (show Real.pi / 2 + width ≤ 2 ^ J * momentumNorm p by unfold width; nlinarith)
    have h₂ := theta_zero width_pos width_le_half_pi
      (show Real.pi / 2 + width ≤ 2 ^ J * 2 * momentumNorm p by
        unfold width
        nlinarith [Real.pi_pos])
    exact hf (by rw [h₁, h₂, sub_self])

/-- (C.3) with its plateau and outer radius dilated to one and two. -/
noncomputable def unitProfile (p : ℝ × ℝ) : ℝ :=
  theta width ((Real.pi / 3) * momentumNorm p)

private theorem norm_axis (x : ℝ) : momentumNorm (x, 0) = |x| := by
  simp [momentumNorm, Real.sqrt_sq_eq_abs]

/-- A point in the transition of the current low-pass cutoff at each scale. -/
noncomputable def middleMomentum (J : ℕ) : ℝ × ℝ := (Real.pi / 2 * radius J, 0)

theorem middleMomentum_cutoffs (J : ℕ) :
    cutoff J (middleMomentum J) = 1 / 2 ∧ cutoff (J + 1) (middleMomentum J) = 0 := by
  have hpow : 0 < (2 : ℝ) ^ J := by positivity
  have hr : 0 < radius J := inv_pos.mpr hpow
  have hscaled : (2 : ℝ) ^ J * momentumNorm (middleMomentum J) = Real.pi / 2 := by
    unfold middleMomentum
    rw [norm_axis, abs_of_pos (mul_pos (by positivity) hr), radius]
    field_simp
  constructor
  · rw [cutoff, hscaled]
    exact theta_middle width_pos width_le_half_pi
  · unfold cutoff
    rw [pow_succ, mul_right_comm, hscaled]
    exact theta_zero width_pos width_le_half_pi (by unfold width; linarith [Real.pi_pos])

theorem middleMomentum_mem_shell (J : ℕ) : shell J (middleMomentum J) ≠ 0 := by
  rw [shell, (middleMomentum_cutoffs J).1, (middleMomentum_cutoffs J).2]
  norm_num

theorem unitProfile_middle : unitProfile (3 / 2, 0) = 1 / 2 := by
  unfold unitProfile
  rw [norm_axis, abs_of_nonneg (by norm_num),
    show Real.pi / 3 * (3 / 2) = Real.pi / 2 by ring]
  exact theta_middle width_pos width_le_half_pi

theorem landedProfile_middle :
    (1 / 2 : ℝ) < honeycombShellCutoff (3 / 2, 0) := by
  have ha : (0 : ℝ) < 7 / 12 := by norm_num
  have hb : (0 : ℝ) < 1 - 7 / 12 := by norm_num
  have hlt : expNegInvGlue (1 - 7 / 12) < expNegInvGlue (7 / 12) := by
    simp only [expNegInvGlue, not_le.mpr ha, not_le.mpr hb, ite_false, Real.exp_lt_exp,
      neg_lt_neg_iff]
    norm_num
  have harg : (4 - ((3 / 2 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) / 3 = 7 / 12 := by norm_num
  unfold honeycombShellCutoff
  simp only [harg, Real.smoothTransition]
  apply (lt_div_iff₀ (Real.smoothTransition.pos_denom _)).mpr
  linarith

private theorem unitProfile_one_iff (p : ℝ × ℝ) :
    unitProfile p = 1 ↔ momentumNorm p ≤ 1 := by
  unfold unitProfile
  rw [theta_one_iff width_pos width_le_half_pi (mul_nonneg (by positivity) (momentumNorm_nonneg p))]
  have hpi : 0 < Real.pi / 3 := by positivity
  rw [show Real.pi / 2 - width = (Real.pi / 3) * 1 by unfold width; ring]
  exact mul_le_mul_iff_right₀ hpi

private theorem landedProfile_one_iff (p : ℝ × ℝ) :
    honeycombShellCutoff p = 1 ↔ momentumNorm p ≤ 1 := by
  rw [honeycombShellCutoff, Real.smoothTransition.eq_one_iff_one_le]
  have hs : momentumNorm p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · intro h
    by_contra! hn
    nlinarith
  · intro h
    nlinarith [momentumNorm_nonneg p]

theorem unitProfile_ne_landed_dilation (a : ℝ) (ha : 0 < a) :
    ¬ ∀ p : ℝ × ℝ, unitProfile p = honeycombShellCutoff (a • p) := by
  intro heq
  have h₁ := (landedProfile_one_iff (a, 0)).mp
    (by simpa using (heq (1, 0)).symm.trans ((unitProfile_one_iff (1, 0)).mpr (by
      rw [norm_axis]; norm_num)))
  have h₂ := (unitProfile_one_iff (a⁻¹, 0)).mp (by
    rw [heq]
    apply (landedProfile_one_iff _).mpr
    change momentumNorm (a * a⁻¹, a * 0) ≤ 1
    rw [mul_inv_cancel₀ ha.ne', mul_zero, norm_axis]
    norm_num)
  rw [norm_axis, abs_of_pos ha] at h₁
  rw [norm_axis, abs_of_pos (inv_pos.mpr ha), inv_le_one₀ ha] at h₂
  have ha₁ : a = 1 := le_antisymm h₁ h₂
  apply (ne_of_gt landedProfile_middle)
  simpa [ha₁, unitProfile_middle] using (heq (3 / 2, 0)).symm

end TiltedIsing.Impl.Reference.GMT17NativeShell
