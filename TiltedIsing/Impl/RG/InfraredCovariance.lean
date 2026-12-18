-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAnalytic
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic

/-!
# Infrared covariance kernels

The shell-specific consequences of Lemma 5.18 [`lem:infrared-covariance`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped InnerProductSpace FourierTransform ContDiff

/-- The continuous interpolation of the unphased shell covariance. -/
noncomputable def shellCovarianceInterpolation (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (x : ℝ × ℝ) : ℂ :=
  shellInverseFourierInterpolation (shellMultiplier D j flavor) x

/-- The continuous interpolation of the unphased linear shell covariance. -/
noncomputable def linearShellCovarianceInterpolation (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (x : ℝ × ℝ) : ℂ :=
  shellInverseFourierInterpolation (linearShellMultiplier D j flavor) x

/-- The continuous interpolation of `r_{j,ω}=g_{j,ω}-g^lin_{j,ω}` from Lemma 5.18 [`lem:infrared-covariance`]. -/
noncomputable def shellCovarianceRemainderInterpolation (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (x : ℝ × ℝ) : ℂ :=
  shellCovarianceInterpolation D j flavor x - linearShellCovarianceInterpolation D j flavor x

/-- The rescaled local symbol `s_j · ĝ_{j,ω}(s_j q)` on the common annulus. -/
noncomputable def rescaledShellMultiplier (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  (infraredScale D j : ℂ) * shellMultiplier D j flavor
    (infraredScale D j * q.1, infraredScale D j * q.2)

/-- The rescaled linear comparison multiplier `s_j · ĝ^lin(s_j q)`. -/
noncomputable def rescaledLinearShellMultiplier (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  (infraredScale D j : ℂ) * linearShellMultiplier D j flavor
    (infraredScale D j * q.1, infraredScale D j * q.2)

/-- The rescaled comparison symbol `(ĝ-ĝ^lin)(s_j q)` on the common annulus. This is the
source's `b_j(q/s_j)` symbol (the proof of Lemma 5.18 [`lem:infrared-covariance`]); no extra scale factor occurs. -/
noncomputable def rescaledShellMultiplierRemainder (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  shellMultiplier D j flavor (infraredScale D j * q.1, infraredScale D j * q.2) -
    linearShellMultiplier D j flavor
      (infraredScale D j * q.1, infraredScale D j * q.2)

/-- The shell cutoff in the common rescaled coordinates `q ↦ s_j q`. -/
noncomputable def rescaledInfraredShellCutoff (D : InfraredShellData) (j : ℕ)
    (q : ℝ × ℝ) : ℝ :=
  infraredShellCutoff D j (infraredScale D j * q.1, infraredScale D j * q.2)

/-- In rescaled coordinates the dyadic cutoff is the fixed difference `χ(q)-χ(2q)`. -/
theorem infraredShellCutoff_scale_eq (D : InfraredShellData) (j : ℕ) (q : ℝ × ℝ) :
    infraredShellCutoff D j (infraredScale D j * q.1, infraredScale D j * q.2) =
      D.chi q - D.chi (2 * q.1, 2 * q.2) := by
  have hs : 0 < infraredScale D j := by
    simp [infraredScale, D.dStar.property]
  have hfirst :
      (infraredScale D j * q.1 * (infraredScale D j)⁻¹,
        infraredScale D j * q.2 * (infraredScale D j)⁻¹) = q := by
    ext <;> field_simp
  have hsecond :
      (infraredScale D j * q.1 * (infraredScale D (j + 1))⁻¹,
        infraredScale D j * q.2 * (infraredScale D (j + 1))⁻¹) =
        (2 * q.1, 2 * q.2) := by
    rw [infraredScale_succ]
    ext <;> field_simp [ne_of_gt hs] <;> ring
  rw [infraredShellCutoff, hfirst, hsecond]

/-- The rescaled shell cutoff has uniform Gevrey-2 bounds, independent of the scale index. -/
theorem rescaledInfraredShellCutoff_isGevreyTwo (D : InfraredShellData) (j : ℕ) :
    IsGevreyTwo (rescaledInfraredShellCutoff D j) := by
  have hchi : IsGevreyTwo (fun q : ℝ × ℝ => D.chi q) := D.chi_gevreyTwo
  have hchi2 : IsGevreyTwo (fun q : ℝ × ℝ => D.chi ((2 : ℝ) • q)) := by
    have hscaled :=
      isGevreyTwo_translate_scale D.chi D.chi_gevreyTwo (0, 0) (2 : ℝ) (by norm_num)
    have heq : (fun q : ℝ × ℝ => D.chi ((0, 0) + (2 : ℝ) • q)) =
        fun q => D.chi ((2 : ℝ) • q) := by
      funext q
      congr 1
      ext <;> simp
    rw [← heq]
    exact hscaled
  have hdiff : IsGevreyTwo
      (fun q : ℝ × ℝ => D.chi q - D.chi ((2 : ℝ) * q.1, (2 : ℝ) * q.2)) := by
    have hvec (q : ℝ × ℝ) : ((2 : ℝ) * q.1, (2 : ℝ) * q.2) = (2 : ℝ) • q := by
      ext <;> simp
    have hchi2' : IsGevreyTwo
        (fun q : ℝ × ℝ => D.chi ((2 : ℝ) * q.1, (2 : ℝ) * q.2)) := by
      simpa only [hvec] using hchi2
    exact isGevreyTwo_sub hchi hchi2'
  have heq : rescaledInfraredShellCutoff D j =
      fun q : ℝ × ℝ => D.chi q - D.chi ((2 : ℝ) * q.1, (2 : ℝ) * q.2) := by
    funext q
    exact infraredShellCutoff_scale_eq D j q
  rw [heq]
  exact hdiff

/-- In the common annulus coordinates, the shifted dispersion retains uniform Gevrey-2 bounds
under the dyadic dilation (the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem rescaledLocalDispersion_isGevreyTwo (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) :
    IsGevreyTwo (fun q : ℝ × ℝ => localDispersion D flavor
      (infraredScale D j * q.1, infraredScale D j * q.2)) := by
  have hs : 0 < infraredScale D j := by
    simp [infraredScale, D.dStar.property]
  have h := isGevreyTwo_translate_scale D.D D.D_gevreyTwo (D.p flavor)
    (infraredScale D j) hs
  have heq : (fun q : ℝ × ℝ => D.D (D.p flavor + infraredScale D j • q)) =
      fun q => localDispersion D flavor
        (infraredScale D j * q.1, infraredScale D j * q.2) := by
    funext q
    change D.D (D.p flavor + infraredScale D j • q) =
      D.D (D.p flavor + (infraredScale D j * q.1, infraredScale D j * q.2))
    have hsmul : infraredScale D j • q =
        (infraredScale D j * q.1, infraredScale D j * q.2) := by
      change (infraredScale D j * q.1, infraredScale D j * q.2) = _
      rfl
    rw [hsmul]
  rw [← heq]
  exact h

/-- The local dispersion divided by the shell scale, which has a uniform nonzero lower bound
on the common rescaled annulus (the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
noncomputable def normalizedRescaledLocalDispersion (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  localDispersion D flavor (infraredScale D j * q.1, infraredScale D j * q.2) /
    (infraredScale D j : ℂ)

/-- The linear dispersion divided by the shell scale in the common rescaled coordinates. -/
noncomputable def normalizedRescaledLinearDispersion (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  linearDispersion D flavor (infraredScale D j * q.1, infraredScale D j * q.2) /
    (infraredScale D j : ℂ)

/-- The common momentum annulus for the (j)th shell, in the local coordinates of
§5.4.1 [`sec:infrared-scales`]. -/
def infraredMomentumAnnulus (D : InfraredShellData) (j : ℕ) : Set (ℝ × ℝ) :=
  {q | infraredScale D j / 2 ≤ momentumNorm q ∧
    momentumNorm q ≤ 2 * infraredScale D j}

/-- The nonlinear shell multiplier vanishes outside the common annulus, by the cutoff
support window (§5.4.1 [`sec:infrared-scales`]). -/
theorem shellMultiplier_eq_zero_of_not_mem_annulus (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ)
    (hq : q ∉ infraredMomentumAnnulus D j) :
    shellMultiplier D j flavor q = 0 := by
  by_cases hcut : infraredShellCutoff D j q = 0
  · simp [shellMultiplier, hcut]
  · have hwindow := infraredShellCutoff_ne_zero_implies_window D j q hcut
    apply False.elim
    apply hq
    change infraredScale D j / 2 ≤ momentumNorm q ∧
      momentumNorm q ≤ 2 * infraredScale D j
    constructor
    · rw [infraredScale_succ D j] at hwindow
      exact hwindow.1
    · exact hwindow.2

/-- The linear shell multiplier has the same compact annulus support. -/
theorem linearShellMultiplier_eq_zero_of_not_mem_annulus (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ)
    (hq : q ∉ infraredMomentumAnnulus D j) :
    linearShellMultiplier D j flavor q = 0 := by
  by_cases hcut : infraredShellCutoff D j q = 0
  · simp [linearShellMultiplier, hcut]
  · have hwindow := infraredShellCutoff_ne_zero_implies_window D j q hcut
    apply False.elim
    apply hq
    change infraredScale D j / 2 ≤ momentumNorm q ∧
      momentumNorm q ≤ 2 * infraredScale D j
    constructor
    · rw [infraredScale_succ D j] at hwindow
      exact hwindow.1
    · exact hwindow.2

/-- Every infrared shell scale is bounded by the chart scale. -/
theorem infraredScale_le_dStar (D : InfraredShellData) (j : ℕ) :
    infraredScale D j ≤ D.dStar.1 := by
  have hpow : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  simpa [infraredScale] using
    (div_le_self (le_of_lt D.dStar.property) hpow)

/-- The nonlinear and linear dispersions have uniform simple-zero lower bounds on the shell
annulus (§5.4.1 [`sec:infrared-scales`]). -/
theorem shellDispersion_lower_bounds_on_annulus (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ)
    (hq : q ∈ infraredMomentumAnnulus D j) :
    ∃ c : {x : ℝ // 0 < x},
      c.1 * (infraredScale D j / 2) ≤ ‖localDispersion D flavor q‖ ∧
        c.1 * (infraredScale D j / 2) ≤ ‖linearDispersion D flavor q‖ := by
  obtain ⟨c, hc⟩ := local_and_linear_dispersion_lower_bound D
  have hscale := infraredScale_le_dStar D j
  have hqwindow : infraredScale D j / 2 ≤ momentumNorm q ∧
      momentumNorm q ≤ 2 * infraredScale D j := by
    change infraredScale D j / 2 ≤ momentumNorm q ∧
      momentumNorm q ≤ 2 * infraredScale D j at hq
    exact hq
  have hqchart : momentumNorm q ≤ 4 * D.dStar.1 := by
    nlinarith [hscale, hqwindow.2, D.dStar.property]
  have hlow := hc flavor q hqchart
  refine ⟨c, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hqwindow.1 (le_of_lt c.property)).trans hlow.1
  · exact (mul_le_mul_of_nonneg_left hqwindow.1 (le_of_lt c.property)).trans hlow.2

/-- The radial cutoff takes values in the unit interval, by monotonicity and its prescribed
values below radius one and above radius two. -/
theorem infraredCutoff_value_bounds (D : InfraredShellData) (q : ℝ × ℝ) :
    0 ≤ D.chi q ∧ D.chi q ≤ 1 := by
  have hzero : D.chi (0, 0) = 1 :=
    D.chi_one (0, 0) (by simp [momentumNorm])
  have htwo : D.chi (2, 0) = 0 :=
    D.chi_zero (2, 0) (by norm_num [momentumNorm])
  constructor
  · by_cases hq : 2 ≤ momentumNorm q
    · rw [D.chi_zero q hq]
    · have hq' : momentumNorm q ≤ 2 := le_of_not_ge hq
      have hq'' : momentumNorm q ≤ momentumNorm (2, 0) := by
        norm_num [momentumNorm] at hq' ⊢
        exact hq'
      have h := D.chi_antitone q (2, 0) hq''
      rw [htwo] at h
      exact h
  · have h := D.chi_antitone (0, 0) q (by simp [momentumNorm])
    rw [hzero] at h
    exact h

/-- The shell cutoff itself is bounded in absolute value by one. -/
theorem infraredShellCutoff_abs_le_one (D : InfraredShellData) (j : ℕ)
    (q : ℝ × ℝ) : |infraredShellCutoff D j q| ≤ 1 := by
  have h0 := infraredCutoff_value_bounds D
    (q.1 * (infraredScale D j)⁻¹, q.2 * (infraredScale D j)⁻¹)
  have h1 := infraredCutoff_value_bounds D
    (q.1 * (infraredScale D (j + 1))⁻¹,
      q.2 * (infraredScale D (j + 1))⁻¹)
  change |D.chi (q.1 * (infraredScale D j)⁻¹, q.2 * (infraredScale D j)⁻¹) -
    D.chi (q.1 * (infraredScale D (j + 1))⁻¹,
      q.2 * (infraredScale D (j + 1))⁻¹)| ≤ 1
  rcases h0 with ⟨h00, h01⟩
  rcases h1 with ⟨h10, h11⟩
  rw [abs_le]
  constructor <;> nlinarith

/-- On the common annulus, the nonlinear multiplier has the expected (s_j^{-1}) bound. -/
theorem shellMultiplier_norm_le_on_annulus (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ)
    (hq : q ∈ infraredMomentumAnnulus D j) :
    ∃ c : {x : ℝ // 0 < x},
      ‖shellMultiplier D j flavor q‖ ≤ 2 / (c.1 * infraredScale D j) := by
  obtain ⟨c, hlow, _⟩ := shellDispersion_lower_bounds_on_annulus D j flavor q hq
  have hs : 0 < infraredScale D j := by
    simp [infraredScale, D.dStar.property]
  have hlower : 0 < c.1 * (infraredScale D j / 2) :=
    mul_pos c.property (div_pos hs (by norm_num))
  have hden : 0 < ‖localDispersion D flavor q‖ :=
    lt_of_lt_of_le hlower hlow
  have hdenne : localDispersion D flavor q ≠ 0 := by
    intro hz
    simp [hz] at hden
  have hnum := infraredShellCutoff_abs_le_one D j q
  refine ⟨c, ?_⟩
  rw [shellMultiplier, dif_pos hdenne, norm_div, Complex.norm_real]
  calc
    |infraredShellCutoff D j q| / ‖localDispersion D flavor q‖ ≤
        1 / ‖localDispersion D flavor q‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ 1 / (c.1 * (infraredScale D j / 2)) :=
      one_div_le_one_div_of_le hlower hlow
    _ = 2 / (c.1 * infraredScale D j) := by
      field_simp [ne_of_gt c.property, ne_of_gt hs]

/-- The linear shell multiplier has the same inverse-scale bound on the common annulus. -/
theorem linearShellMultiplier_norm_le_on_annulus (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ)
    (hq : q ∈ infraredMomentumAnnulus D j) :
    ∃ c : {x : ℝ // 0 < x},
      ‖linearShellMultiplier D j flavor q‖ ≤ 2 / (c.1 * infraredScale D j) := by
  obtain ⟨c, _, hlow⟩ := shellDispersion_lower_bounds_on_annulus D j flavor q hq
  have hs : 0 < infraredScale D j := by
    simp [infraredScale, D.dStar.property]
  have hlower : 0 < c.1 * (infraredScale D j / 2) :=
    mul_pos c.property (div_pos hs (by norm_num))
  have hden : 0 < ‖linearDispersion D flavor q‖ := lt_of_lt_of_le hlower hlow
  have hdenne : linearDispersion D flavor q ≠ 0 := by
    intro hz
    simp [hz] at hden
  have hnum := infraredShellCutoff_abs_le_one D j q
  refine ⟨c, ?_⟩
  rw [linearShellMultiplier, dif_pos hdenne, norm_div, Complex.norm_real]
  calc
    |infraredShellCutoff D j q| / ‖linearDispersion D flavor q‖ ≤
        1 / ‖linearDispersion D flavor q‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ 1 / (c.1 * (infraredScale D j / 2)) :=
      one_div_le_one_div_of_le hlower hlow
    _ = 2 / (c.1 * infraredScale D j) := by
      field_simp [ne_of_gt c.property, ne_of_gt hs]

/-- Scaling the two momentum coordinates by a positive number scales the momentum radius by the
same factor. -/
theorem momentumNorm_scale (q : ℝ × ℝ) (s : ℝ) (hs : 0 < s) :
    momentumNorm (s * q.1, s * q.2) = s * momentumNorm q := by
  have h := momentumNorm_div (s * q.1, s * q.2) s hs
  have hcoord : ((s * q.1) / s, (s * q.2) / s) = q := by
    ext <;> field_simp
  rw [hcoord] at h
  simpa [mul_comm] using (div_eq_iff (ne_of_gt hs)).1 h.symm

/-- Both rescaled denominators stay uniformly away from zero on the common annulus, by the
simple-zero lower bounds (the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem normalizedRescaledDispersion_lower_bounds (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ)
    (hq : 1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2) :
    ∃ c : {x : ℝ // 0 < x},
      c.1 / 2 ≤ ‖normalizedRescaledLocalDispersion D j flavor q‖ ∧
      c.1 / 2 ≤ ‖normalizedRescaledLinearDispersion D j flavor q‖ := by
  have hs : 0 < infraredScale D j := by
    simp [infraredScale, D.dStar.property]
  have hscaled :
      (infraredScale D j * q.1, infraredScale D j * q.2) ∈ infraredMomentumAnnulus D j := by
    change infraredScale D j / 2 ≤
        momentumNorm (infraredScale D j * q.1, infraredScale D j * q.2) ∧
      momentumNorm (infraredScale D j * q.1, infraredScale D j * q.2) ≤
        2 * infraredScale D j
    rw [momentumNorm_scale q _ hs]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hq.1 hs.le]
    · nlinarith [mul_le_mul_of_nonneg_left hq.2 hs.le]
  obtain ⟨c, hlocal, hlinear⟩ :=
    shellDispersion_lower_bounds_on_annulus D j flavor _ hscaled
  refine ⟨c, ?_, ?_⟩
  · change c.1 / 2 ≤
      ‖localDispersion D flavor (infraredScale D j * q.1, infraredScale D j * q.2) /
        (infraredScale D j : ℂ)‖
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    apply (le_div_iff₀ hs).2
    nlinarith [hlocal]
  · change c.1 / 2 ≤
      ‖linearDispersion D flavor (infraredScale D j * q.1, infraredScale D j * q.2) /
        (infraredScale D j : ℂ)‖
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    apply (le_div_iff₀ hs).2
    nlinarith [hlinear]

/-- On the common annulus the rescaled shell symbols are exactly the cutoff divided by the
scale-normalized nonlinear and linear dispersions, respectively (the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem rescaledShellMultipliers_normalized_formula (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ)
    (hq : 1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2) :
    rescaledShellMultiplier D j flavor q =
        (rescaledInfraredShellCutoff D j q : ℂ) /
          normalizedRescaledLocalDispersion D j flavor q ∧
      rescaledLinearShellMultiplier D j flavor q =
        (rescaledInfraredShellCutoff D j q : ℂ) /
          normalizedRescaledLinearDispersion D j flavor q := by
  obtain ⟨c, hlocal, hlinear⟩ := normalizedRescaledDispersion_lower_bounds D j flavor q hq
  have hs : 0 < infraredScale D j := by
    simp [infraredScale, D.dStar.property]
  have hlocalPos : 0 < ‖normalizedRescaledLocalDispersion D j flavor q‖ :=
    lt_of_lt_of_le (div_pos c.property (by norm_num)) hlocal
  have hlinearPos : 0 < ‖normalizedRescaledLinearDispersion D j flavor q‖ :=
    lt_of_lt_of_le (div_pos c.property (by norm_num)) hlinear
  have hlocalNe : normalizedRescaledLocalDispersion D j flavor q ≠ 0 :=
    norm_pos_iff.mp hlocalPos
  have hlinearNe : normalizedRescaledLinearDispersion D j flavor q ≠ 0 :=
    norm_pos_iff.mp hlinearPos
  have hrawLocalNe : localDispersion D flavor
      (infraredScale D j * q.1, infraredScale D j * q.2) ≠ 0 := by
    intro hz
    apply hlocalNe
    simp [normalizedRescaledLocalDispersion, hz]
  have hrawLinearNe : linearDispersion D flavor
      (infraredScale D j * q.1, infraredScale D j * q.2) ≠ 0 := by
    intro hz
    apply hlinearNe
    simp [normalizedRescaledLinearDispersion, hz]
  constructor
  · simp [rescaledShellMultiplier, rescaledInfraredShellCutoff,
      shellMultiplier, normalizedRescaledLocalDispersion, hrawLocalNe]
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne', hrawLocalNe]
    <;> ring
  · simp [rescaledLinearShellMultiplier, rescaledInfraredShellCutoff,
      linearShellMultiplier, normalizedRescaledLinearDispersion, hrawLinearNe]
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne', hrawLinearNe]
    <;> ring

/-- The scaled nonlinear multiplier is supported on the fixed annulus
(1/2 le |q| le 2). -/
theorem rescaledShellMultiplier_ne_zero_implies_common_annulus
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (h : rescaledShellMultiplier D j flavor q ≠ 0) :
    1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2 := by
  have hs : 0 < infraredScale D j := by
    simp [infraredScale, D.dStar.property]
  have hraw : shellMultiplier D j flavor
      (infraredScale D j * q.1, infraredScale D j * q.2) ≠ 0 := by
    intro hz
    apply h
    simp [rescaledShellMultiplier, hz]
  have hmem : (infraredScale D j * q.1, infraredScale D j * q.2) ∈
      infraredMomentumAnnulus D j := by
    by_contra hnot
    exact hraw (shellMultiplier_eq_zero_of_not_mem_annulus D j flavor _ hnot)
  change infraredScale D j / 2 ≤
      momentumNorm (infraredScale D j * q.1, infraredScale D j * q.2) ∧
    momentumNorm (infraredScale D j * q.1, infraredScale D j * q.2) ≤
      2 * infraredScale D j at hmem
  rw [momentumNorm_scale q _ hs] at hmem
  constructor
  · apply (mul_le_mul_iff_of_pos_left hs).mp
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmem.1
  · apply (mul_le_mul_iff_of_pos_left hs).mp
    have h : infraredScale D j * momentumNorm q ≤ infraredScale D j * 2 := by
      nlinarith [hmem.2]
    exact h

/-- The zeroth order rescaled nonlinear symbol is uniformly bounded on the fixed annulus. -/
theorem rescaledShellMultiplier_norm_le_on_common_annulus
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (hq : 1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2) :
    ∃ c : {x : ℝ // 0 < x},
      ‖rescaledShellMultiplier D j flavor q‖ ≤ 2 / c.1 := by
  have hs : 0 < infraredScale D j := by
    simp [infraredScale, D.dStar.property]
  have hscaled : (infraredScale D j * q.1, infraredScale D j * q.2) ∈
      infraredMomentumAnnulus D j := by
    change infraredScale D j / 2 ≤
        momentumNorm (infraredScale D j * q.1, infraredScale D j * q.2) ∧
      momentumNorm (infraredScale D j * q.1, infraredScale D j * q.2) ≤
        2 * infraredScale D j
    rw [momentumNorm_scale q _ hs]
    constructor
    · have h := (mul_le_mul_iff_of_pos_left hs).mpr hq.1
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    · have h := (mul_le_mul_iff_of_pos_left hs).mpr hq.2
      nlinarith [h]
  obtain ⟨c, hbound⟩ :=
    shellMultiplier_norm_le_on_annulus D j flavor
      (infraredScale D j * q.1, infraredScale D j * q.2) hscaled
  refine ⟨c, ?_⟩
  rw [rescaledShellMultiplier, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc
    infraredScale D j *
        ‖shellMultiplier D j flavor
          (infraredScale D j * q.1, infraredScale D j * q.2)‖ ≤
      infraredScale D j * (2 / (c.1 * infraredScale D j)) :=
        mul_le_mul_of_nonneg_left hbound (le_of_lt hs)
    _ = 2 / c.1 := by
      field_simp [ne_of_gt hs, ne_of_gt c.property]
      <;> ring

/-- The zeroth order rescaled linear symbol is uniformly bounded on the common annulus. -/
theorem rescaledLinearShellMultiplier_norm_le_on_common_annulus
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (hq : 1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2) :
    ∃ c : {x : ℝ // 0 < x},
      ‖rescaledLinearShellMultiplier D j flavor q‖ ≤ 2 / c.1 := by
  have hs : 0 < infraredScale D j := by
    simp [infraredScale, D.dStar.property]
  have hscaled : (infraredScale D j * q.1, infraredScale D j * q.2) ∈
      infraredMomentumAnnulus D j := by
    change infraredScale D j / 2 ≤
        momentumNorm (infraredScale D j * q.1, infraredScale D j * q.2) ∧
      momentumNorm (infraredScale D j * q.1, infraredScale D j * q.2) ≤
        2 * infraredScale D j
    rw [momentumNorm_scale q _ hs]
    constructor
    · have h := (mul_le_mul_iff_of_pos_left hs).mpr hq.1
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    · have h := (mul_le_mul_iff_of_pos_left hs).mpr hq.2
      nlinarith [h]
  obtain ⟨c, hbound⟩ :=
    linearShellMultiplier_norm_le_on_annulus D j flavor
      (infraredScale D j * q.1, infraredScale D j * q.2) hscaled
  refine ⟨c, ?_⟩
  rw [rescaledLinearShellMultiplier, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hs]
  calc
    infraredScale D j *
        ‖linearShellMultiplier D j flavor
          (infraredScale D j * q.1, infraredScale D j * q.2)‖ ≤
      infraredScale D j * (2 / (c.1 * infraredScale D j)) :=
        mul_le_mul_of_nonneg_left hbound (le_of_lt hs)
    _ = 2 / c.1 := by
      field_simp [ne_of_gt hs, ne_of_gt c.property]

/-- The scaled nonlinear-minus-linear comparison symbol is also supported on the fixed
annulus (1/2 le |q| le 2). -/
theorem rescaledShellMultiplierRemainder_eq_zero_of_not_mem_common_annulus
    (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (hq : ¬ (1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2)) :
    rescaledShellMultiplierRemainder D j flavor q = 0 := by
  have hs : 0 < infraredScale D j := by
    simp [infraredScale, D.dStar.property]
  have hnonlin : rescaledShellMultiplier D j flavor q = 0 := by
    by_contra h
    exact hq (rescaledShellMultiplier_ne_zero_implies_common_annulus D j flavor q h)
  have hrawNonlin : shellMultiplier D j flavor
      (infraredScale D j * q.1, infraredScale D j * q.2) = 0 := by
    have hscaled : (infraredScale D j : ℂ) *
        shellMultiplier D j flavor
          (infraredScale D j * q.1, infraredScale D j * q.2) = 0 := by
      simpa [rescaledShellMultiplier] using hnonlin
    exact (mul_eq_zero.mp hscaled).resolve_left
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hs))
  have hlin : linearShellMultiplier D j flavor
      (infraredScale D j * q.1, infraredScale D j * q.2) = 0 := by
    by_contra hraw
    have hmem : (infraredScale D j * q.1, infraredScale D j * q.2) ∈
        infraredMomentumAnnulus D j := by
      by_contra hnot
      exact hraw (linearShellMultiplier_eq_zero_of_not_mem_annulus D j flavor _ hnot)
    change infraredScale D j / 2 ≤
        momentumNorm (infraredScale D j * q.1, infraredScale D j * q.2) ∧
      momentumNorm (infraredScale D j * q.1, infraredScale D j * q.2) ≤
        2 * infraredScale D j at hmem
    rw [momentumNorm_scale q _ hs] at hmem
    apply hq
    constructor
    · apply (mul_le_mul_iff_of_pos_left hs).mp
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmem.1
    · apply (mul_le_mul_iff_of_pos_left hs).mp
      have h : infraredScale D j * momentumNorm q ≤ infraredScale D j * 2 := by
        nlinarith [hmem.2]
      exact h
  simp [rescaledShellMultiplierRemainder, hrawNonlin, hlin]

/-- Sampling the continuous interpolation at an integer vector recovers `shellCovariance`. -/
theorem shellCovarianceInterpolation_at_lattice (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (x : ℤ × ℤ) :
    shellCovarianceInterpolation D j flavor ((x.1 : ℝ), (x.2 : ℝ)) =
      shellCovariance D j flavor x := by
  simp [shellCovarianceInterpolation, shellInverseFourierInterpolation,
    shellCovariance, shellInverseFourier, momentumPairing]

/-- Sampling the continuous linear interpolation at an integer vector recovers
`linearShellCovariance`. -/
theorem linearShellCovarianceInterpolation_at_lattice (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (x : ℤ × ℤ) :
    linearShellCovarianceInterpolation D j flavor ((x.1 : ℝ), (x.2 : ℝ)) =
      linearShellCovariance D j flavor x := by
  simp [linearShellCovarianceInterpolation, shellInverseFourierInterpolation,
    linearShellCovariance, shellInverseFourier, momentumPairing]

/-- The shell cutoff is even, by the evenness of the radial cutoff. -/
theorem infraredShellCutoff_even (D : InfraredShellData) (j : ℕ) (q : ℝ × ℝ) :
    infraredShellCutoff D j (-q) = infraredShellCutoff D j q := by
  unfold infraredShellCutoff
  change D.chi (-q.1 * (infraredScale D j)⁻¹,
      -q.2 * (infraredScale D j)⁻¹) -
      D.chi (-q.1 * (infraredScale D (j + 1))⁻¹,
        -q.2 * (infraredScale D (j + 1))⁻¹) =
    D.chi (q.1 * (infraredScale D j)⁻¹, q.2 * (infraredScale D j)⁻¹) -
      D.chi (q.1 * (infraredScale D (j + 1))⁻¹,
        q.2 * (infraredScale D (j + 1))⁻¹)
  have h0 :
      (-q.1 * (infraredScale D j)⁻¹, -q.2 * (infraredScale D j)⁻¹) =
        -(q.1 * (infraredScale D j)⁻¹, q.2 * (infraredScale D j)⁻¹) := by
    ext <;> simp
  have h1 :
      (-q.1 * (infraredScale D (j + 1))⁻¹,
        -q.2 * (infraredScale D (j + 1))⁻¹) =
        -(q.1 * (infraredScale D (j + 1))⁻¹,
          q.2 * (infraredScale D (j + 1))⁻¹) := by
    ext <;> simp
  rw [h0, h1, D.chi_even, D.chi_even]

/-- The linearized dispersion is odd in its local momentum coordinate. -/
theorem linearDispersion_neg (D : InfraredShellData) (flavor : Fin 2) (q : ℝ × ℝ) :
    linearDispersion D flavor (-q) = -linearDispersion D flavor q := by
  simp [linearDispersion]

/-- The linear shell multiplier is odd. -/
theorem linearShellMultiplier_neg (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (q : ℝ × ℝ) :
    linearShellMultiplier D j flavor (-q) = -linearShellMultiplier D j flavor q := by
  by_cases hq : linearDispersion D flavor q = 0
  · have hneg : linearDispersion D flavor (-q) = 0 := by
      rw [linearDispersion_neg]
      simp [hq]
    simp [linearShellMultiplier, hq, hneg]
  · have hneg : linearDispersion D flavor (-q) ≠ 0 := by
      rw [linearDispersion_neg]
      exact neg_ne_zero.mpr hq
    simp [linearShellMultiplier, hq, infraredShellCutoff_even,
      linearDispersion_neg, div_neg]

/-- The unphased linear lattice covariance is odd. -/
theorem linearShellCovariance_neg (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (x : ℤ × ℤ) :
    linearShellCovariance D j flavor (-x) = -linearShellCovariance D j flavor x := by
  rw [← linearShellCovarianceInterpolation_at_lattice D j flavor (-x),
    ← linearShellCovarianceInterpolation_at_lattice D j flavor x]
  have h := shellInverseFourierInterpolation_odd_of_odd
    (linearShellMultiplier D j flavor) (linearShellMultiplier_neg D j flavor)
    ((x.1 : ℝ), (x.2 : ℝ))
  simpa [linearShellCovarianceInterpolation, Prod.neg_mk, momentumPairing] using h

/-- Oddness also holds for the full continuous Fourier interpolation. -/
theorem linearShellCovarianceInterpolation_neg (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (x : ℝ × ℝ) :
    linearShellCovarianceInterpolation D j flavor (-x) =
      -linearShellCovarianceInterpolation D j flavor x :=
  shellInverseFourierInterpolation_odd_of_odd
    (linearShellMultiplier D j flavor) (linearShellMultiplier_neg D j flavor) x

/-- The shell cutoff vanishes at zero momentum because both radial cutoff values equal one. -/
theorem infraredShellCutoff_zero (D : InfraredShellData) (j : ℕ) :
    infraredShellCutoff D j (0, 0) = 0 := by
  simp [infraredShellCutoff]

/-- Both shell multipliers vanish at zero momentum; the local dispersion itself has a zero there. -/
theorem shellMultiplier_zero (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) :
    shellMultiplier D j flavor (0, 0) = 0 := by
  simp [shellMultiplier, localDispersion, infraredShellCutoff_zero]

/-- The linear comparison multiplier vanishes at zero momentum. -/
theorem linearShellMultiplier_zero (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) :
    linearShellMultiplier D j flavor (0, 0) = 0 := by
  have hzero : linearDispersion D flavor (0, 0) = 0 := by
    exact (D.differential flavor).map_zero
  simp [linearShellMultiplier, hzero]

/-- The totalized nonlinear shell multiplier is smooth on the full momentum plane. Near the
simple zero its cutoff vanishes; on the remaining shell annulus the denominator is nonzero
(§5.4.1 [`sec:infrared-scales`]). -/
theorem shellMultiplier_contDiff (D : InfraredShellData) (j : ℕ) (flavor : Fin 2) :
    ContDiff ℝ ∞ (shellMultiplier D j flavor) := by
  let s := infraredScale D j
  let U : Set (ℝ × ℝ) := {q | s / 4 < momentumNorm q ∧ momentumNorm q < 3 * s}
  let V : Set (ℝ × ℝ) :=
    {q | momentumNorm q < s / 2} ∪ {q | 2 * s < momentumNorm q}
  have hs : 0 < s := by
    dsimp [s, infraredScale]
    exact div_pos D.dStar.property (by positivity)
  have hnorm : Continuous momentumNorm := by fun_prop [momentumNorm]
  have hUopen : IsOpen U := by
    dsimp [U]
    exact (isOpen_Ioi.preimage hnorm).inter (isOpen_Iio.preimage hnorm)
  have hVopen : IsOpen V := by
    dsimp [V]
    exact (isOpen_Iio.preimage hnorm).union (isOpen_Ioi.preimage hnorm)
  have hcover : U ∪ V = Set.univ := by
    ext q
    constructor
    · intro _
      simp
    · intro _
      by_cases hsmall : momentumNorm q < s / 2
      · exact Or.inr (Or.inl hsmall)
      · by_cases hlarge : 2 * s < momentumNorm q
        · exact Or.inr (Or.inr hlarge)
        · left
          constructor
          · have hs2 : s / 4 < s / 2 := by linarith
            exact lt_of_lt_of_le hs2 (le_of_not_gt hsmall)
          · have hqle : momentumNorm q ≤ 2 * s := le_of_not_gt hlarge
            exact lt_of_le_of_lt hqle (by linarith)
  obtain ⟨c, hc⟩ := local_and_linear_dispersion_lower_bound D
  have hdisp_ne : ∀ q ∈ U, localDispersion D flavor q ≠ 0 := by
    intro q hq hzero
    change s / 4 < momentumNorm q ∧ momentumNorm q < 3 * s at hq
    have hqpos : 0 < momentumNorm q := lt_trans (by positivity) hq.1
    have hq4 : momentumNorm q ≤ 4 * D.dStar.1 := by
      have h3 : momentumNorm q < 3 * s := hq.2
      have hsD : s ≤ D.dStar.1 := by
        dsimp [s]
        exact infraredScale_le_dStar D j
      nlinarith
    have hlow := (hc flavor q hq4).1
    rw [hzero] at hlow
    have hpos : 0 < c.1 * momentumNorm q := mul_pos c.property hqpos
    have hlow' : c.1 * momentumNorm q ≤ 0 := by simpa using hlow
    linarith
  have hchi : ContDiff ℝ ∞ D.chi := D.chi_gevreyTwo.1
  have hcutR : ContDiff ℝ ∞ (infraredShellCutoff D j) := by
    unfold infraredShellCutoff
    apply ContDiff.sub
    · exact hchi.comp (by fun_prop)
    · exact hchi.comp (by fun_prop)
  have hcut : ContDiff ℝ ∞ (fun q : ℝ × ℝ => (infraredShellCutoff D j q : ℂ)) := by
    exact Complex.ofRealCLM.contDiff.comp hcutR
  have hdisp : ContDiff ℝ ∞ (localDispersion D flavor) := by
    change ContDiff ℝ ∞ (fun q => D.D (D.p flavor + q))
    exact D.D_gevreyTwo.1.comp (contDiff_const.add contDiff_id)
  let quotient : ℝ × ℝ → ℂ := fun q =>
    (infraredShellCutoff D j q : ℂ) * (localDispersion D flavor q)⁻¹
  have hquotient : ContDiffOn ℝ ∞ quotient U := by
    have hcutOnU : ContDiffOn ℝ ∞
        (fun q : ℝ × ℝ => (infraredShellCutoff D j q : ℂ)) U :=
      hcut.contDiffOn.mono (Set.subset_univ U)
    have hdispOnU : ContDiffOn ℝ ∞ (localDispersion D flavor) U :=
      hdisp.contDiffOn.mono (Set.subset_univ U)
    have hdispInvOnU : ContDiffOn ℝ ∞ (fun q => (localDispersion D flavor q)⁻¹) U :=
      hdispOnU.inv (fun q hq => hdisp_ne q hq)
    exact hcutOnU.mul hdispInvOnU
  have hOnU : ContDiffOn ℝ ∞ (shellMultiplier D j flavor) U := by
    apply hquotient.congr
    intro q hq
    simp [shellMultiplier, quotient, div_eq_mul_inv, hdisp_ne q hq]
  have hzeroOnV : ∀ q ∈ V, shellMultiplier D j flavor q = 0 := by
    intro q hq
    rcases hq with hq | hq
    · have hcut0 := infraredShellCutoff_eq_zero_below D j q (by
        dsimp [s] at hq ⊢
        rw [infraredScale_succ]
        linarith)
      simp [shellMultiplier, hcut0]
    · have hcut0 := infraredShellCutoff_eq_zero_above D j q (by
        dsimp [s] at hq ⊢
        exact hq)
      simp [shellMultiplier, hcut0]
  have hOnV : ContDiffOn ℝ ∞ (shellMultiplier D j flavor) V := by
    apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ))).contDiffOn.congr
    intro q hq
    exact hzeroOnV q hq
  exact contDiff_of_contDiffOn_union_of_isOpen hOnU hOnV hcover hUopen hVopen

/-- The nonlinear shell multiplier is compactly supported in the source shell ball. -/
theorem shellMultiplier_hasCompactSupport (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) : HasCompactSupport (shellMultiplier D j flavor) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) _)
  intro q hq
  change shellMultiplier D j flavor q ≠ 0 at hq
  have hcut : infraredShellCutoff D j q ≠ 0 := by
    intro hz
    apply hq
    simp [shellMultiplier, hz]
  have hwindow := infraredShellCutoff_ne_zero_implies_window D j q hcut
  have hnorm : ‖q‖ ≤ 2 * infraredScale D j :=
    (momentumProductNorm_le q).trans hwindow.2
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

/-- The compactly supported nonlinear multiplier is integrable on momentum space. -/
theorem shellMultiplier_integrable (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) : Integrable (shellMultiplier D j flavor) := by
  exact (shellMultiplier_contDiff D j flavor).continuous.integrable_of_hasCompactSupport
    (shellMultiplier_hasCompactSupport D j flavor)

/-- The linear comparison multiplier is smooth across zero because the shell cutoff vanishes
on a neighborhood of zero, and it is smooth away from zero by invertibility of the differential.
The same cutoff also makes the totalized quotient smooth at the outer edge of its support. -/
theorem linearShellMultiplier_contDiff (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) : ContDiff ℝ ∞ (linearShellMultiplier D j flavor) := by
  let s := infraredScale D j
  let U : Set (ℝ × ℝ) := {q | s / 4 < momentumNorm q ∧ momentumNorm q < 3 * s}
  let V : Set (ℝ × ℝ) :=
    {q | momentumNorm q < s / 2} ∪ {q | 2 * s < momentumNorm q}
  have hs : 0 < s := by
    dsimp [s, infraredScale]
    exact div_pos D.dStar.property (by positivity)
  have hnorm : Continuous momentumNorm := by fun_prop [momentumNorm]
  have hUopen : IsOpen U := by
    dsimp [U]
    exact (isOpen_Ioi.preimage hnorm).inter (isOpen_Iio.preimage hnorm)
  have hVopen : IsOpen V := by
    dsimp [V]
    exact (isOpen_Iio.preimage hnorm).union (isOpen_Ioi.preimage hnorm)
  have hcover : U ∪ V = Set.univ := by
    ext q
    constructor
    · intro _
      simp
    · intro _
      by_cases hsmall : momentumNorm q < s / 2
      · exact Or.inr (Or.inl hsmall)
      · by_cases hlarge : 2 * s < momentumNorm q
        · exact Or.inr (Or.inr hlarge)
        · left
          constructor
          · have hs2 : s / 4 < s / 2 := by linarith
            exact lt_of_lt_of_le hs2 (le_of_not_gt hsmall)
          · have hqle : momentumNorm q ≤ 2 * s := le_of_not_gt hlarge
            exact lt_of_le_of_lt hqle (by linarith)
  obtain ⟨c, hc⟩ := local_and_linear_dispersion_lower_bound D
  have hdisp_ne : ∀ q ∈ U, linearDispersion D flavor q ≠ 0 := by
    intro q hq hzero
    change s / 4 < momentumNorm q ∧ momentumNorm q < 3 * s at hq
    have hqpos : 0 < momentumNorm q := lt_trans (by positivity) hq.1
    have hq4 : momentumNorm q ≤ 4 * D.dStar.1 := by
      have hsD : s ≤ D.dStar.1 := by
        dsimp [s]
        exact infraredScale_le_dStar D j
      nlinarith [hq.2]
    have hlow := (hc flavor q hq4).2
    rw [hzero] at hlow
    have hpos : 0 < c.1 * momentumNorm q := mul_pos c.property hqpos
    have hlow' : c.1 * momentumNorm q ≤ 0 := by simpa using hlow
    linarith
  have hcutR : ContDiff ℝ ∞ (infraredShellCutoff D j) := by
    unfold infraredShellCutoff
    exact (D.chi_gevreyTwo.1.comp (by fun_prop)).sub
      (D.chi_gevreyTwo.1.comp (by fun_prop))
  have hcut : ContDiff ℝ ∞
      (fun q : ℝ × ℝ => (infraredShellCutoff D j q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hcutR
  have hdisp : ContDiff ℝ ∞ (linearDispersion D flavor) := by
    exact D.differential flavor |>.contDiff
  let quotient : ℝ × ℝ → ℂ := fun q =>
    (infraredShellCutoff D j q : ℂ) * (linearDispersion D flavor q)⁻¹
  have hquotient : ContDiffOn ℝ ∞ quotient U := by
    have hcutOnU : ContDiffOn ℝ ∞
        (fun q : ℝ × ℝ => (infraredShellCutoff D j q : ℂ)) U :=
      hcut.contDiffOn.mono (Set.subset_univ U)
    have hdispOnU : ContDiffOn ℝ ∞ (linearDispersion D flavor) U :=
      hdisp.contDiffOn.mono (Set.subset_univ U)
    have hdispInvOnU : ContDiffOn ℝ ∞
        (fun q => (linearDispersion D flavor q)⁻¹) U :=
      hdispOnU.inv (fun q hq => hdisp_ne q hq)
    exact hcutOnU.mul hdispInvOnU
  have hOnU : ContDiffOn ℝ ∞ (linearShellMultiplier D j flavor) U := by
    apply hquotient.congr
    intro q hq
    simp [linearShellMultiplier, quotient, div_eq_mul_inv, hdisp_ne q hq]
  have hzeroOnV : ∀ q ∈ V, linearShellMultiplier D j flavor q = 0 := by
    intro q hq
    rcases hq with hq | hq
    · have hcut0 := infraredShellCutoff_eq_zero_below D j q (by
        dsimp [s] at hq ⊢
        rw [infraredScale_succ]
        linarith)
      simp [linearShellMultiplier, hcut0]
    · have hcut0 := infraredShellCutoff_eq_zero_above D j q (by
        dsimp [s] at hq ⊢
        exact hq)
      simp [linearShellMultiplier, hcut0]
  have hOnV : ContDiffOn ℝ ∞ (linearShellMultiplier D j flavor) V := by
    apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ))).contDiffOn.congr
    intro q hq
    exact hzeroOnV q hq
  exact contDiff_of_contDiffOn_union_of_isOpen hOnU hOnV hcover hUopen hVopen

/-- The linear comparison multiplier has the same compact shell support. -/
theorem linearShellMultiplier_hasCompactSupport (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) : HasCompactSupport (linearShellMultiplier D j flavor) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) _)
  intro q hq
  change linearShellMultiplier D j flavor q ≠ 0 at hq
  have hcut : infraredShellCutoff D j q ≠ 0 := by
    intro hz
    apply hq
    simp [linearShellMultiplier, hz]
  have hwindow := infraredShellCutoff_ne_zero_implies_window D j q hcut
  have hnorm : ‖q‖ ≤ 2 * infraredScale D j :=
    (momentumProductNorm_le q).trans hwindow.2
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnorm

/-- Integrability of the smooth compactly supported linear comparison multiplier. -/
theorem linearShellMultiplier_integrable (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) : Integrable (linearShellMultiplier D j flavor) := by
  exact (linearShellMultiplier_contDiff D j flavor).continuous.integrable_of_hasCompactSupport
    (linearShellMultiplier_hasCompactSupport D j flavor)

/-- The first coordinate derivative of a continuous interpolation. -/
noncomputable def shellPartialX (f : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  fun x => fderiv ℝ f x (1, 0)

/-- The second coordinate derivative of a continuous interpolation. -/
noncomputable def shellPartialY (f : ℝ × ℝ → ℂ) : ℝ × ℝ → ℂ :=
  fun x => fderiv ℝ f x (0, 1)

/-- Repeated first-coordinate derivatives. -/
noncomputable def shellPartialXIterate : ℕ → (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)
  | 0, f => f
  | n + 1, f => shellPartialX (shellPartialXIterate n f)

/-- Repeated second-coordinate derivatives. -/
noncomputable def shellPartialYIterate : ℕ → (ℝ × ℝ → ℂ) → (ℝ × ℝ → ℂ)
  | 0, f => f
  | n + 1, f => shellPartialY (shellPartialYIterate n f)

/-- The mixed partial indexed by the two entries of a multi-index. The convention is to take
the second-coordinate derivatives first, then the first-coordinate derivatives; for the smooth
Fourier interpolations the result agrees with any ordering of the same multi-index. -/
noncomputable def shellMultiPartial (f : ℝ × ℝ → ℂ) (α : ℕ × ℕ) : ℝ × ℝ → ℂ :=
  shellPartialXIterate α.1 (shellPartialYIterate α.2 f)

/-! ### Source clauses of `lem:infrared-covariance` -/

/-- The concrete Hilbert space for the shell Gram representations: complex `L²` on the
momentum annulus. -/
noncomputable abbrev InfraredMomentumL2 (D : InfraredShellData) (j : ℕ) :=
  Lp ℂ 2 (volume.restrict (infraredMomentumAnnulus D j))

/-- A Gram representation of a lattice kernel by vectors in the shell momentum `L²` space.
The source kernel is `f (x-y) = ⟪A x, B y⟫`; both families have the indicated norm bound. -/
def HasInfraredGramRepresentation (D : InfraredShellData) (j : ℕ)
    (f : ℤ × ℤ → ℂ) (bound : ℝ) : Prop :=
  ∃ A B : (ℤ × ℤ) → InfraredMomentumL2 D j,
    (∀ x y, f (x - y) = ⟪A x, B y⟫_ℂ) ∧
    (∀ x, ‖A x‖ ≤ bound) ∧ (∀ y, ‖B y‖ ≤ bound)

/-- The weighted lattice `ℓ¹` norm at shell scale `s` and decay parameter `c`. -/
noncomputable def infraredWeightedL1 (s c : ℝ) (f : ℤ × ℤ → ℂ) : ℝ :=
  ∑' x : ℤ × ℤ,
    Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖f x‖

end TiltedIsing.Impl.RG

