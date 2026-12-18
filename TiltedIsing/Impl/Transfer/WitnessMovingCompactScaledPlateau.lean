-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingCompactPlateau
import all TiltedIsing.Impl.Transfer.WitnessMovingCompactPlateau
import Mathlib.Tactic

/-! # A bare-symbol plateau proportional to the sampled outer scale -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem movingFixedChartRadius_gt_of_matrixBound (F : DressedDispersionSourceFastFamily)
    (s A : ℝ) (hs : 0 < s) (hA : 0 < A) (hsF : s ≤ F.s₀.val)
    (hMatrix : (dressedSourceChartControl F.source).matrixBound ≤ A) :
    let C := dressedSourceChartControl F.source
    let d := min 1 (s / (4 * A))
    d < C.fixedChartRadius ∧ d ≤ F.s₀.1 / (4 * C.matrixBound) := by
  let C := dressedSourceChartControl F.source
  let d := min 1 (s / (4 * A))
  have hα := dressedSourceFastScale_spec F.source
  have hS := dressedDispersionSourceSmallScale_spec F.source
  have hE := dressedSourceContinuityEpsilon_spec F.source
  have hK := C.matrixBound_pos
  have hd : 0 < d := lt_min one_pos (by positivity)
  have hds : d ≤ F.s₀.val / (4 * C.matrixBound) :=
    (min_le_right _ _).trans ((div_le_div_of_nonneg_left hs.le
      (mul_pos (by norm_num) hK) (mul_le_mul_of_nonneg_left hMatrix (by norm_num))).trans
      (div_le_div_of_nonneg_right hsF (by positivity)))
  refine ⟨?_, hds⟩
  let y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar :=
    ⟨(0,(0,0)), by
      have hz : 0 ≤ F.toSmall.bStar * F.toSmall.s₀.1 :=
        mul_nonneg F.bStar_pos.le F.s₀.property.le
      simpa [physicalChartParameterNorm] using hz⟩
  let q : ℝ × ℝ := (d,0)
  have hq : momentumNorm q = d := by
    simp [q, momentumNorm, Real.sqrt_sq_eq_abs, abs_of_pos hd]
  have hone : physicalDispersionAdaptedCutoff (sourceFastSetup F y) q = 1 := by
    apply F.toSmall.plusCutoff_one_nearCenter (F.toSmall.sourceParameter y)
    rw [hq]
    exact le_min (min_le_left _ _) hds
  have hsC : F.s₀.1 ≤ C.scaleBound :=
    F.s₀_small.trans (hα.2.1.trans (hS.2.1.trans hE.2.1))
  have hbC : F.bStar ≤ C.scaleBound :=
    F.bStar_small.trans (hα.2.1.trans (hS.2.1.trans hE.2.1))
  have hcut : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.val q ≠ 0 := by
    have hh := dressedDispersionSourceFamilySetup_cutoff_eq F.toSmall.toSourceFamily
      (F.toSmall.sourceParameter y) q
    change physicalDispersionAdaptedCutoff (sourceFastSetup F y) q =
      dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.val q at hh
    rw [← hh, hone]
    exact one_ne_zero
  have hpoint : dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.val = F.source.chart.p 0 := by
    simpa [dressedDispersionFamilyChartPoint, physicalChartPosition, y] using
      (physicalParameterLocalInverseData F.source.chart.D (F.source.chart.p 0)
        (F.source.chart.simpleZero 0)).π_zero
  have h := C.plusSupportInFixedChart F.s₀.1 F.s₀.property hsC F.bStar F.bStar_pos hbC
    y.val y.property q hcut
  rw [hpoint] at h
  obtain ⟨m,n,hn⟩ := h
  have hm' : d ≤ |d - 2 * Real.pi * (m : ℝ)| := by
    have hd1 : d ≤ 1 := min_le_left _ _
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      exact (show d ≤ d - 2 * Real.pi * (m : ℝ) by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (show (m : ℝ) ≤ 0 by linarith)]).trans
        (le_abs_self _)
    · simp [abs_of_pos hd]
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      exact (show d ≤ -(d - 2 * Real.pi * (m : ℝ)) by
        nlinarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left hm' Real.pi_pos.le]).trans (neg_le_abs _)
  refine (hm'.trans ?_).trans_lt hn
  have ht : ((Complex.equivRealProd (F.source.chart.p 0) + q -
      Complex.equivRealProd (F.source.chart.p 0) - dressedDispersionFamilyPeriod m n).1) =
      d - 2 * Real.pi * (m : ℝ) := by simp [dressedDispersionFamilyPeriod, q]
  rw [← ht]
  unfold momentumNorm
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- A compact liquid set and a common chart-matrix bound give a
bare-symbol sublevel proportional to the outer scale. The constant
precedes the scale and all moving charts (Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem witnessMoving_symbolSublevel_uniform_scaled {ι : Type*}
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (weight : ι → K)
    (A : ℝ) (hA : 0 < A) :
    ∃ δ > 0, ∀ (family : ι → DressedDispersionSourceFastFamily) (s : ℝ),
      0 < s → s ≤ 1 → (∀ i, s ≤ (family i).s₀.val) →
      (∀ i, (dressedSourceChartControl (family i).source).matrixBound ≤ A) →
      (∀ i z, (sourceFastSetup (family i) z).mu =
        kasteleynSymbol (weight i).val.toLiquidHoneycombWeights) →
      (∀ i, Complex.equivRealProd ((family i).source.chart.p 0) =
        liquidRootPlus (weight i).val.toLiquidHoneycombWeights) →
      (∀ i, Complex.equivRealProd ((family i).source.chart.p 1) =
        liquidRootMinus (weight i).val.toLiquidHoneycombWeights) →
      ∀ i z k, ‖(sourceFastSetup (family i) z).mu k‖ < δ * s →
        physicalDispersionCutoff (sourceFastSetup (family i) z) k = 1 := by
  obtain ⟨_, _, r, c, e, _, _, _, hc, he, _, _, hlocal, haway⟩ :=
    fatPattern_uniformSimpleZeroBounds K hK
  let d := min 1 (1 / (4 * A)) / 4
  have hd : 0 < d := div_pos (lt_min one_pos (by positivity)) (by norm_num)
  let δ := min (c * d) e
  refine ⟨δ, lt_min (mul_pos hc hd) he, ?_⟩
  intro family s hs hs₁ hscale hmatrix hμ hplus hminus i z k hk
  let w := weight i
  let P := sourceFastSetup (family i) z
  let q := physicalTorusChartDifference k (0,0)
  obtain ⟨m,n,hrec⟩ := physicalTorusChartDifference_reconstruct_shell k (0,0)
  have hrec' : k = q + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
    change k = (0 : ℝ × ℝ) + q + _ at hrec
    simpa only [zero_add] using hrec
  change ‖P.mu k‖ < δ * s at hk
  rw [hrec', P.mu_periodic, show P.mu = _ from hμ i z] at hk
  change ‖normalizedLiquidSymbol w.val q‖ < δ * s at hk
  change physicalDispersionCutoff P k = 1
  rw [hrec', physicalDispersionCutoff_periodic]
  have hsmall : δ * s ≤ e :=
    (mul_le_of_le_one_right (lt_min (mul_pos hc hd) he).le hs₁).trans (min_le_right _ _)
  have hthreshold : δ * s ≤ c * (d * s) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le
  have hplateau (v : ℝ × ℝ) (hv : momentumNorm v < d * s) :
      physicalDispersionCutoff P (Complex.equivRealProd ((family i).source.chart.p 0) + v) = 1 ∧
      physicalDispersionCutoff P (Complex.equivRealProd ((family i).source.chart.p 1) + v) = 1 := by
    let F := family i
    let C := dressedSourceChartControl F.source
    obtain ⟨hfix, hmat⟩ :=
      movingFixedChartRadius_gt_of_matrixBound F s A hs hA (hscale i) (hmatrix i)
    have hds : d * s ≤ min 1 (s / (4 * A)) / 4 := by
      unfold d
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine le_min ((mul_le_of_le_one_left hs.le (min_le_left _ _)).trans hs₁) ?_
      calc
        _ ≤ (1 / (4 * A)) * s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le
        _ = _ := by ring
    have hv' : momentumNorm v < min (F.s₀.val / (16 * C.matrixBound)) (C.fixedChartRadius / 2) := by
      have h := hv.trans_le hds
      have hmat' := div_le_div_of_nonneg_right hmat (by norm_num : (0 : ℝ) ≤ 4)
      rw [div_div, show 4 * C.matrixBound * 4 = 16 * C.matrixBound by ring] at hmat'
      exact lt_min (h.trans_le hmat') (by linarith only [h, hfix, momentumNorm_nonneg v])
    exact ⟨F.physicalCutoff_eq_one_near_barePlus z v hv',
      F.physicalCutoff_eq_one_near_bareMinus z v hv'⟩
  have hnear : normalizedLiquidRootDistance w.val q < r := by
    by_contra! h
    exact (not_lt_of_ge (hsmall.trans
      (haway w.val w.property q (witnessMoving_centered_mem_square k) h))) hk
  rcases min_lt_iff.mp hnear with hp | hm
  · let v := q - normalizedLiquidRoot w.val true
    have hg := hlocal w.val w.property true v hp
    rw [show normalizedLiquidRoot w.val true + v = q by dsimp [v]; abel] at hg
    have hvd : momentumNorm v < d * s := by
      exact lt_of_mul_lt_mul_left (hg.trans_lt (hk.trans_le hthreshold)) hc.le
    have h := (hplateau v hvd).1
    change physicalDispersionCutoff P (Complex.equivRealProd ((family i).source.chart.p 0) + v) = 1 at h
    rw [hplus i] at h
    change physicalDispersionCutoff P (normalizedLiquidRoot w.val true + v) = 1 at h
    rwa [show normalizedLiquidRoot w.val true + v = q by dsimp [v]; abel] at h
  · let v := q - normalizedLiquidRoot w.val false
    have hg := hlocal w.val w.property false v hm
    rw [show normalizedLiquidRoot w.val false + v = q by dsimp [v]; abel] at hg
    have hvd : momentumNorm v < d * s := by
      exact lt_of_mul_lt_mul_left (hg.trans_lt (hk.trans_le hthreshold)) hc.le
    have h := (hplateau v hvd).2
    change physicalDispersionCutoff P (Complex.equivRealProd ((family i).source.chart.p 1) + v) = 1 at h
    rw [hminus i] at h
    change physicalDispersionCutoff P (normalizedLiquidRoot w.val false + v) = 1 at h
    rwa [show normalizedLiquidRoot w.val false + v = q by dsimp [v]; abel] at h

end TiltedIsing.Impl.Transfer
