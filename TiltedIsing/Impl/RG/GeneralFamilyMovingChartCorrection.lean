-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartScale
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffRemainder
import Mathlib.Tactic

/-! # The moving covariance correction

§5.4.1 [`sec:infrared-scales`]; §5.4.3 [`sec:physical-matching`]. The difference between the physical outer
low-pass and the native low-pass is taken in the same local coordinates
and divided by the full moving dispersion.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter
open scoped ContDiff Topology

/-- The difference of the two cutoffs on the common moving coordinates. -/
@[expose] noncomputable def movingNativeCorrectionNumerator (O : AdaptedInfraredCutoffData)
    (q : ℝ × ℝ) : ℂ :=
  ((adaptedInfraredCutoff O 0 q - nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q : ℝ) : ℂ)

/-- The part of the physical slow covariance removed by the native low-pass. -/
@[expose] noncomputable def movingNativeCorrectionSymbol (O : AdaptedInfraredCutoffData)
    (i : Fin 2) (q : ℝ × ℝ) : ℂ :=
  movingNativeCorrectionNumerator O q / localDispersion O.shell i q

/-- The removed covariance and the native low-pass add to the original
physical outer low-pass with the same moving denominator. -/
theorem movingNativeCorrection_add_native (O : AdaptedInfraredCutoffData)
    (i : Fin 2) (q : ℝ × ℝ) :
    movingNativeCorrectionSymbol O i q +
      (nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q : ℂ) /
        localDispersion O.shell i q =
      (adaptedInfraredCutoff O 0 q : ℂ) / localDispersion O.shell i q := by
  simp only [movingNativeCorrectionSymbol, movingNativeCorrectionNumerator, Complex.ofReal_sub,
    sub_div, sub_add_cancel]

private theorem movingAnnulus_closed (O : AdaptedInfraredCutoffData) :
    IsClosed (adaptedInfraredMomentumAnnulus O 0) := by
  have h : Continuous (fun q : ℝ × ℝ => momentumNorm (O.A q)) := by
    fun_prop [momentumNorm]
  exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)

/-- The change of cutoff vanishes outside the elliptic annulus of the
outer shell. It vanishes on the common plateau about the moving zero. -/
theorem movingNativeCorrection_support (O : AdaptedInfraredCutoffData) :
    Function.support (movingNativeCorrectionNumerator O) ⊆ adaptedInfraredMomentumAnnulus O 0 := by
  intro q hq
  let s := O.shell.dStar.val
  let u := momentumNorm (O.A q)
  have hs : 0 < s := O.shell.dStar.property
  have ho : momentumNorm (O.A ((infraredScale O.shell 0)⁻¹ • q)) = u / s := by
    simp only [infraredScale, pow_zero, div_one, map_smul]
    exact (momentumNorm_scale _ _ (inv_pos.mpr hs)).trans (by dsimp [u, s]; ring)
  have hn : momentumNorm
      ((movingNativeChart O).A ((infraredScale (movingNativeChart O).shell 0)⁻¹ • q)) = u / (s/2) := by
    simp only [infraredScale, pow_zero, div_one]
    change momentumNorm (O.A ((s/2)⁻¹ • q)) = _
    rw [map_smul]
    exact (momentumNorm_scale _ _ (inv_pos.mpr (half_pos hs))).trans (by dsimp [u]; ring)
  simp only [adaptedInfraredMomentumAnnulus, Set.mem_setOf_eq, infraredScale, pow_zero, div_one]
  change s / 2 ≤ u ∧ u ≤ 2 * s
  contrapose! hq
  rw [Function.notMem_support, movingNativeCorrectionNumerator]
  by_cases hlo : s / 2 ≤ u
  · have h : 2 * s < u := hq hlo
    have h₁ : 2 ≤ u/s := (le_div_iff₀ hs).mpr (by linarith)
    have h₂ : 2 ≤ u/(s/2) := (le_div_iff₀ (half_pos hs)).mpr (by linarith)
    have ho' : adaptedInfraredCutoff O 0 q = 0 := O.shell.chi_zero _ (ho ▸ h₁)
    have hn' := (nativeAdaptedInfraredCutoff_spec (movingNativeChart O) 0).2.2 q (hn ▸ h₂)
    simp [ho', hn']
  · have h := lt_of_not_ge hlo
    have h₁ : u/s ≤ 1 := (div_le_one hs).mpr (h.le.trans (by linarith))
    have h₂ : u/(s/2) ≤ 1 := (div_le_one (half_pos hs)).mpr h.le
    have ho' : adaptedInfraredCutoff O 0 q = 1 := O.shell.chi_one _ (ho ▸ h₁)
    have hn' := (nativeAdaptedInfraredCutoff_spec (movingNativeChart O) 0).2.1 q (hn ▸ h₂)
    simp [ho', hn']

/-- The physical dispersion is nonzero at every point of the closed
correction annulus, by the adapted chart margin. -/
theorem movingNativeCorrection_denominator_ne_zero (O : AdaptedInfraredCutoffData)
    (i : Fin 2) {q : ℝ × ℝ} (hq : q ∈ adaptedInfraredMomentumAnnulus O 0) :
    localDispersion O.shell i q ≠ 0 := by
  let s := O.shell.dStar.val
  have h₁ : s / 2 ≤ momentumNorm (O.A q) := by simpa only [s, infraredScale, pow_zero, div_one] using hq.1
  have h₂ : momentumNorm (O.A q) ≤ 2 * s := by simpa only [s, infraredScale, pow_zero, div_one] using hq.2
  have hne : q ≠ 0 := by
    intro h
    subst q
    simp only [map_zero, momentumNorm, Prod.fst_zero, Prod.snd_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      add_zero, Real.sqrt_zero] at h₁
    exact (not_le_of_gt (half_pos O.shell.dStar.property)) h₁
  have hnorm : ‖q‖ ≤ 2 * s * ‖O.A.symm.toContinuousLinearMap‖ := by
    calc
      ‖q‖ = ‖O.A.symm (O.A q)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * ‖O.A q‖ :=
        O.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖O.A.symm.toContinuousLinearMap‖ * (2 * s) :=
        mul_le_mul_of_nonneg_left ((momentumProductNorm_le _).trans h₂) (norm_nonneg _)
      _ = _ := by ring
  have hr : 2 * s * ‖O.A.symm.toContinuousLinearMap‖ <
      shellLocalRadius O.shell.toShellDispersionData i :=
    O.adapted_chart_margin.trans_le (by fin_cases i <;> simp)
  have hball : q ∈ Metric.ball (0 : ℝ × ℝ) (shellLocalRadius O.shell.toShellDispersionData i) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hnorm.trans_lt hr
  obtain ⟨_, hc, hlow⟩ := shellLocalRadius_spec O.shell.toShellDispersionData i
  have hqpos := (norm_pos_iff.mpr hne).trans_le (momentumProductNorm_le q)
  exact norm_pos_iff.mp ((mul_pos hc hqpos).trans_le (hlow q hball).1)

/-- The same cutoff change is smooth on the closed annulus and locally
zero off it, including at the actual Fermi point. -/
theorem movingNativeCorrection_regular (O : AdaptedInfraredCutoffData) (i : Fin 2) :
    ContDiff ℝ ∞ (movingNativeCorrectionSymbol O i) ∧
    Function.support (movingNativeCorrectionSymbol O i) ⊆ adaptedInfraredMomentumAnnulus O 0 := by
  have hO : ContDiff ℝ ∞ (adaptedInfraredCutoff O 0) :=
    O.shell.chi_gevreyTwo.1.comp (O.A.contDiff.comp (contDiff_id.const_smul _))
  have hN : ContDiff ℝ ∞ (movingNativeCorrectionNumerator O) :=
    Complex.ofRealCLM.contDiff.comp (hO.sub (nativeAdaptedInfraredCutoff_spec _ 0).1)
  have hD : ContDiff ℝ ∞ (localDispersion O.shell i) :=
    O.shell.D_gevreyTwo.1.comp (contDiff_const.add contDiff_id)
  have hzero (q) (hq : q ∉ adaptedInfraredMomentumAnnulus O 0) :
      movingNativeCorrectionSymbol O i q = 0 := by
    have he := Function.notMem_support.mp (fun h => hq (movingNativeCorrection_support O h))
    simp [movingNativeCorrectionSymbol, he]
  refine ⟨?_, fun q hq => by_contradiction (fun h => hq (hzero q h))⟩
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : q ∈ adaptedInfraredMomentumAnnulus O 0
  · change ContDiffAt ℝ ∞
      (fun x => movingNativeCorrectionNumerator O x * (localDispersion O.shell i x)⁻¹) q
    exact hN.contDiffAt.mul
      (hD.contDiffAt.inv (movingNativeCorrection_denominator_ne_zero O i hq))
  · apply contDiff_const.contDiffAt.congr_of_eventuallyEq (f := fun _ : ℝ × ℝ => (0 : ℂ))
    filter_upwards [(movingAnnulus_closed O).isOpen_compl.mem_nhds hq] with p hp
    exact hzero p hp

end TiltedIsing.Impl.RG.Weak51

