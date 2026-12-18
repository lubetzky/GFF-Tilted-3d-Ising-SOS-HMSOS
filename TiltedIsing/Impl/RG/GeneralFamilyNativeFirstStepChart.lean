-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyNativeInfraredCorrection
public import TiltedIsing.Impl.RG.FirstParametersCutoff
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynMoving
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedShells
import Mathlib.Tactic

/-! # The parallel native chart inside the first-step slow plateau

§5.4.1 [`sec:infrared-scales`]. Shrinking the initial dyadic scale keeps the dispersion
and its differential fixed and places every native shell in the slow region.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Lozenge Dimers

/-- Shrink the initial scale of an adapted chart without changing its
denominator, endpoints or coordinate map. -/
private noncomputable def adaptedChartAtSmallerScale (A : AdaptedInfraredCutoffData)
    (s : {x : ℝ // 0 < x}) (hs : s.val ≤ A.shell.dStar.val) :
    AdaptedInfraredCutoffData :=
  { A with
    shell := { A.shell with
      dStar := s
      chart_radius := (by linarith [A.shell.chart_radius])
      dStar_small := fun i => by linarith [A.shell.dStar_small i]
      zero_separation := (by linarith [A.shell.zero_separation]) }
    adapted_chart_margin :=
      (mul_le_mul_of_nonneg_right (by linarith : 2*s.val ≤ 2*A.shell.dStar.val)
        (norm_nonneg _)).trans_lt A.adapted_chart_margin
    adapted_separation_margin :=
      (mul_le_mul_of_nonneg_right (by linarith : 2*s.val ≤ 2*A.shell.dStar.val)
        (norm_nonneg _)).trans_lt A.adapted_separation_margin }

/-- A nonzero native low-pass multiplier lies in the specified slow
neighborhood once the initial scale has the corresponding margin. -/
theorem nativeAdaptedInfraredCutoff_inside_of_radius
    (A : AdaptedInfraredCutoffData) (d : ℝ)
    (hmargin : 2 * A.shell.dStar.val * ‖A.A.symm.toContinuousLinearMap‖ ≤ d)
    (j : ℕ) (q : ℝ × ℝ) (hq : nativeAdaptedInfraredCutoff A j q ≠ 0) :
    ‖q‖ ≤ d := by
  let s := infraredScale A.shell j
  let u := A.A (s⁻¹ • q)
  have hs : 0 < s := div_pos A.shell.dStar.property (by positivity)
  have hs₀ : s ≤ A.shell.dStar.val := by
    apply div_le_self A.shell.dStar.property.le
    exact one_le_pow₀ (by norm_num)
  have hu : momentumNorm u < 2 :=
    lt_of_not_ge fun h => hq ((nativeAdaptedInfraredCutoff_spec A j).2.2 q h)
  have heq : q = s • A.A.symm u := by simp [u, smul_smul, hs.ne']
  calc
    ‖q‖ = s * ‖A.A.symm u‖ := by
      nth_rw 1 [heq]
      rw [norm_smul, Real.norm_of_nonneg hs.le]
    _ ≤ s * (‖A.A.symm.toContinuousLinearMap‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (A.A.symm.toContinuousLinearMap.le_opNorm u) hs.le
    _ ≤ s * (‖A.A.symm.toContinuousLinearMap‖ * 2) := by
      gcongr
      exact (momentumProductNorm_le _).trans hu.le
    _ ≤ d := by
      rw [show s * (‖A.A.symm.toContinuousLinearMap‖ * 2) =
        2*s*‖A.A.symm.toContinuousLinearMap‖ by ring]
      exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans hmargin

/-- The native first-step chart may be selected below any positive
initial-scale cap, with its dispersion and two physical endpoints fixed. -/
theorem nativeFirstStepChart_exists_withScaleCap
    (D : FirstIntegrationCutoff) (cap : ℝ) (hcap : 0 < cap) :
    ∃ A : AdaptedInfraredCutoffData,
      A.shell.dStar.val ≤ cap ∧ A.shell.D = kasteleynSymbol D.weights ∧
      A.shell.p 0 = liquidRootPlus D.weights ∧ A.shell.p 1 = liquidRootMinus D.weights ∧
      2 * A.shell.dStar.val * ‖A.A.symm.toContinuousLinearMap‖ ≤ D.d.val ∧
      ∀ (j : ℕ) (i : Fin 2) (q : ℝ × ℝ),
        nativeAdaptedInfraredCutoff A j q ≠ 0 → D.chi (A.shell.p i + q) = 1 := by
  let w := D.weights
  let S := kasteleynDressedDispersionSource w
  let b := dressedSourceFastScale S
  have hb : 0 < b := (dressedSourceFastScale_spec S).1
  let F := (kasteleynMovingFastFamily w ⟨b,hb⟩ b hb le_rfl le_rfl).toSmall
  let y := dressedSourceZeroParameter F
  let A := F.adaptedShellData y
  let P := dressedDispersionSourceFamilySetup F.toSourceFamily y
  have hy : P.y = (0, 0, 0) := rfl
  have hP₀ : P.p0 = kasteleynFamilyPoint w 0 := rfl
  have hplus : physicalDispersionPlusPoint P = P.p0 := by
    unfold physicalDispersionPlusPoint physicalChartPosition
    rw [hy]
    change (physicalParameterLocalInverseData P.D P.p0 P.hp0).π
      ((P.s0.val : ℂ) * (0 : ℂ)) = P.p0
    rw [mul_zero]
    exact (physicalParameterLocalInverseData P.D P.p0 P.hp0).π_zero
  have hμ : P.mu = kasteleynSymbol w := funext (kasteleynBareDispersion_plane w)
  have hD : A.shell.D = kasteleynSymbol w := by
    change (F.sourceShellData y).D = _
    rw [F.sourceShellData_D_eq]
    change physicalDressedDispersion P = _
    funext k
    simp [physicalDressedDispersion, physicalDispersionJetPlus, physicalDispersionJetMinus, hy, hμ]
  have hp (i : Fin 2) :
      A.shell.p i = if i = 0 then liquidRootPlus w else liquidRootMinus w := by
    change (F.sourceShellData y).p i = _
    rw [F.sourceShellData_p_eq]
    change Complex.equivRealProd (physicalDispersionPoint P i) = _
    rw [physicalDispersionPoint, hplus, hP₀]
    fin_cases i <;> simp [kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd,
      liquidRootPlus, liquidRootMinus]
  let t := min (min cap A.shell.dStar.val) (D.d.val / (16*(‖A.A.symm.toContinuousLinearMap‖+1)))
  have ht : 0 < t := lt_min (lt_min hcap A.shell.dStar.property) (by positivity [D.d.property])
  let B := adaptedChartAtSmallerScale A ⟨t,ht⟩ ((min_le_left _ _).trans (min_le_right _ _))
  have hmargin : 2 * B.shell.dStar.val * ‖B.A.symm.toContinuousLinearMap‖ ≤ D.d.val / 4 := by
    have hle := (le_div_iff₀ (show 0 < 16*(‖A.A.symm.toContinuousLinearMap‖+1)
      by positivity)).1 (min_le_right (min cap A.shell.dStar.val) (D.d.val / _))
    change 2*t*‖A.A.symm.toContinuousLinearMap‖ ≤ D.d.val / 4
    dsimp only [t] at *
    nlinarith [mul_nonneg ht.le (norm_nonneg A.A.symm.toContinuousLinearMap)]
  have hp₀ : B.shell.p 0 = liquidRootPlus w := by
    change A.shell.p 0 = _
    simpa using hp 0
  have hp₁ : B.shell.p 1 = liquidRootMinus w := by
    change A.shell.p 1 = _
    simpa using hp 1
  have hCap : B.shell.dStar.val ≤ cap := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨B,hCap,hD,hp₀,hp₁,hmargin.trans (by linarith [D.d.property]),?_⟩
  intro j i q hq
  have hq' := nativeAdaptedInfraredCutoff_inside_of_radius B (D.d.val / 4) hmargin j q hq
  have hnorm : momentumNorm q < D.d.val := by
    have h₂ : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      momentumNorm q ≤ Real.sqrt 2 * ‖q‖ := momentumNorm_le_sqrt_two_mul_productNorm q
      _ ≤ 2 * ‖q‖ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)
      _ < D.d.val := by linarith [D.d.property]
  apply D.chi_one
  fin_cases i
  · left
    change momentumNorm (B.shell.p 0 + q - liquidRootPlus w) < D.d.val
    simpa only [hp₀,add_sub_cancel_left] using hnorm
  · right
    change momentumNorm (B.shell.p 1 + q - liquidRootMinus w) < D.d.val
    simpa only [hp₁,add_sub_cancel_left] using hnorm

/-- The native chart uses the original liquid dispersion and its two
physical zeros. All dyadic native cutoffs are in the plateau of the
unchanged first-step cutoff. -/
theorem nativeFirstStepChart_exists (D : FirstIntegrationCutoff) :
    ∃ A : AdaptedInfraredCutoffData,
      A.shell.D = kasteleynSymbol D.weights ∧
      A.shell.p 0 = liquidRootPlus D.weights ∧ A.shell.p 1 = liquidRootMinus D.weights ∧
      2 * A.shell.dStar.val * ‖A.A.symm.toContinuousLinearMap‖ ≤ D.d.val ∧
      ∀ (j : ℕ) (i : Fin 2) (q : ℝ × ℝ),
        nativeAdaptedInfraredCutoff A j q ≠ 0 → D.chi (A.shell.p i + q) = 1 := by
  obtain ⟨A,_,hA⟩ := nativeFirstStepChart_exists_withScaleCap D 1 one_pos
  exact ⟨A,hA⟩

end TiltedIsing.Impl.RG.Weak51

