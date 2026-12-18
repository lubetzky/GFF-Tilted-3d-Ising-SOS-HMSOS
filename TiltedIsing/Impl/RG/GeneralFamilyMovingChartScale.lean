-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyNativeInfraredCorrection
public import TiltedIsing.Impl.RG.CoefficientRgMovingOuterCutoff
import Mathlib.Tactic

/-! # A common native scale for the moving infrared charts

§5.4.1 [`sec:infrared-scales`]; §5.4.3 [`sec:physical-matching`]. The physical outer scale is common
before the weight and the moving parameter. Halving it puts the
native low-pass support in the physical outer plateau.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference.GMT17NativeShell

/-- The native initial scale is half the physical outer scale. -/
@[expose] noncomputable def movingNativeScale (s : {x : ℝ // 0 < x}) : {x : ℝ // 0 < x} :=
  ⟨s.val / 2, half_pos s.property⟩

/-- Retain the physical dispersion, roots and coordinate map when installing
the parallel native low-pass at half the outer scale. -/
@[expose] noncomputable def movingNativeChart (O : AdaptedInfraredCutoffData) :
    AdaptedInfraredCutoffData :=
  have hs := O.shell.dStar.property
  have hscale : (movingNativeScale O.shell.dStar).val ≤ O.shell.dStar.val := by
    change O.shell.dStar.val / 2 ≤ O.shell.dStar.val
    linarith
  have hmargin : 2 * (movingNativeScale O.shell.dStar).val *
      ‖O.A.symm.toContinuousLinearMap‖ ≤
      2 * O.shell.dStar.val * ‖O.A.symm.toContinuousLinearMap‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by norm_num)) (norm_nonneg _)
  { O with
    shell := { O.shell with
      dStar := movingNativeScale O.shell.dStar
      chart_radius := by linarith [O.shell.chart_radius]
      dStar_small := fun i => by linarith [O.shell.dStar_small i]
      zero_separation := by linarith [O.shell.zero_separation] }
    adapted_chart_margin := hmargin.trans_lt O.adapted_chart_margin
    adapted_separation_margin := hmargin.trans_lt O.adapted_separation_margin }

/-- In the common adapted coordinates, every native low-pass is supported
where the physical outer low-pass equals one. -/
theorem movingNativeChart_outer_plateau (O : AdaptedInfraredCutoffData)
    (j : ℕ) (q : ℝ × ℝ)
    (hq : nativeAdaptedInfraredCutoff (movingNativeChart O) j q ≠ 0) :
    adaptedInfraredCutoff O 0 q = 1 := by
  let s := O.shell.dStar.val
  let t := infraredScale (movingNativeChart O).shell j
  have hs : 0 < s := O.shell.dStar.property
  have ht : 0 < t := div_pos (half_pos hs) (by positivity)
  have hscale : 2 * t ≤ s := by
    change 2 * (s / 2 / (2 : ℝ)^j) ≤ s
    have h := div_le_self (by positivity : 0 ≤ s / 2) (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ)) (n := j))
    linarith
  have hnorm : momentumNorm (O.A (t⁻¹ • q)) < 2 := by
    by_contra! h
    exact hq ((nativeAdaptedInfraredCutoff_spec (movingNativeChart O) j).2.2 q h)
  have he : O.A (s⁻¹ • q) = (t/s) • O.A (t⁻¹ • q) := by
    rw [← map_smul, smul_smul]
    congr 1
    field_simp
  have hout : momentumNorm (O.A (s⁻¹ • q)) ≤ 1 := by
    rw [he, show momentumNorm ((t/s) • O.A (t⁻¹ • q)) =
      (t/s) * momentumNorm (O.A (t⁻¹ • q)) from
      momentumNorm_scale _ _ (div_pos ht hs)]
    calc
      _ ≤ (t/s) * 2 := mul_le_mul_of_nonneg_left hnorm.le (div_nonneg ht.le hs.le)
      _ ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hs]
        linarith
  exact O.shell.chi_one _ (by simpa [infraredScale, s] using hout)

/-- At the outer scale shared by the matching families, one chooses all
native charts at half that scale. The actual moving centers and the full
dressed dispersion are retained. The plateau is that of the moving
outer low-pass in the translated coordinates. -/
theorem movingNativeCharts_of_commonScale
    {ι : Type*} (F : ι → DressedDispersionSourceExactZeroFamily)
    (s : {x : ℝ // 0 < x}) (hs : ∀ i, (F i).s₀ = s)
    (houter : ∀ i, (F i).s₀.val ≤ coefficientRgMovingOuterScaleLimit (F i).source) :
    ∃ O : ∀ i, DressedSourceParameter (F i).s₀.val (F i).bStar → AdaptedInfraredCutoffData,
      ∀ i z,
        let P := sourceFastSetup (F i).toFast z
        let A := movingNativeChart (O i z)
        (O i z).shell.dStar = s ∧
        A.shell.dStar = movingNativeScale s ∧
        A.shell.p = movingFirstStepFermiPoints (F i).toFast z ∧
        A.shell.D = physicalDressedDispersion P ∧
        (∀ q, linearDispersion A.shell 0 q = physicalDispersionLinearPlus P q) ∧
        (∀ q, A.A q = physicalDispersionCoordinateMap P q) ∧
        (∀ q, (O i z).shell.chi q = P.chi q) ∧
        (∀ q, adaptedInfraredCutoff (O i z) 0 q = physicalDispersionAdaptedCutoff P q) ∧
        ∀ j q, nativeAdaptedInfraredCutoff A j q ≠ 0 → physicalDispersionAdaptedCutoff P q = 1 := by
  choose O hO using fun i => coefficientRgMovingOuterCutoffs_of_scale (F i) (houter i)
  refine ⟨O, fun i z => ?_⟩
  obtain ⟨ht, hp, hD, hlinear, hcoords, hprofile⟩ := hO i z
  have hcut (q : ℝ × ℝ) :
      adaptedInfraredCutoff (O i z) 0 q =
        physicalDispersionAdaptedCutoff (sourceFastSetup (F i).toFast z) q := by
    unfold adaptedInfraredCutoff
    rw [hprofile, hcoords]
    simp only [infraredScale, pow_zero, div_one, ht]
    unfold physicalDispersionAdaptedCutoff
    have hmap := hcoords ((F i).s₀.val⁻¹ • q)
    simp only [map_smul] at hmap
    rw [← hmap]
    congr 1
    rw [hcoords q]
    apply Prod.ext <;> change _ * _ = _ / (F i).s₀.val <;> ring
  refine ⟨ht.trans (hs i), congrArg movingNativeScale (ht.trans (hs i)),
    hp.symm, funext hD, hlinear, hcoords, hprofile, hcut, ?_⟩
  intro j q hq
  exact (hcut q).symm.trans (movingNativeChart_outer_plateau (O i z) j q hq)

end TiltedIsing.Impl.RG.Weak51

