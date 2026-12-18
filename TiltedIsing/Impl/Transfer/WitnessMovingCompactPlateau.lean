-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastPlateau
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynSource
public import TiltedIsing.Impl.RG.UniformSimpleZeroBounds
import Mathlib.Tactic

/-! # Bare-symbol sublevels at the moving cutoff (Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]) -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

private theorem movingFixedChartRadius_gt_of_commonScale (F : DressedDispersionSourceFastFamily)
    (s : ℝ) (hs : 0 < s) (hsF : s ≤ F.s₀.1) :
    let C := dressedSourceChartControl F.source
    let d := min 1 (s ^ 2 / 2)
    d < C.fixedChartRadius ∧ d ≤ F.s₀.1 / (4 * C.matrixBound) := by
  let C := dressedSourceChartControl F.source
  let d := min 1 (s ^ 2 / 2)
  have hα := dressedSourceFastScale_spec F.source
  have hS := dressedDispersionSourceSmallScale_spec F.source
  have hE := dressedSourceContinuityEpsilon_spec F.source
  have hK := C.matrixBound_pos
  have hG := (dressedSourcePointEstimate F.source).pointBound_pos
  have hcap : s ≤ (8 * C.matrixBound * ((dressedSourcePointEstimate F.source).pointBound + 1))⁻¹ :=
    (hsF.trans F.s₀_small).trans hα.2.2.2.1
  have hprod : s * (8 * C.matrixBound * ((dressedSourcePointEstimate F.source).pointBound + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (by simpa only [one_div] using hcap)
  have hquad : s ^ 2 / 2 ≤ F.s₀.1 / (4 * C.matrixBound) := by
    rw [le_div_iff₀ (by positivity)]
    have hsK : 8 * s * C.matrixBound ≤ 1 := by
      nlinarith [mul_nonneg (mul_nonneg hs.le hK.le) hG.le]
    nlinarith [mul_le_mul_of_nonneg_left hsK (show 0 ≤ s / 4 by positivity)]
  have hd : 0 < d := lt_min one_pos (by positivity)
  have hds : d ≤ F.s₀.1 / (4 * C.matrixBound) := (min_le_right _ _).trans hquad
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

/-- A common lower bound on the first-step scale ensures a common bare-zero
plateau radius for the selected matched cutoffs. -/
theorem witnessMoving_barePlateau_uniform {ι : Type*} (family : ι → DressedDispersionSourceFastFamily)
    (s : ℝ) (hs : 0 < s) (hscale : ∀ i, s ≤ (family i).s₀.1) :
    ∃ r > 0, ∀ i z v, momentumNorm v < r →
      physicalDispersionCutoff (sourceFastSetup (family i) z)
        (Complex.equivRealProd ((family i).source.chart.p 0) + v) = 1 ∧
      physicalDispersionCutoff (sourceFastSetup (family i) z)
        (Complex.equivRealProd ((family i).source.chart.p 1) + v) = 1 := by
  let d := min 1 (s ^ 2 / 2)
  have hd : 0 < d := lt_min one_pos (by positivity)
  refine ⟨d/4, by positivity, ?_⟩
  intro i z v hv
  let F := family i
  let C := dressedSourceChartControl F.source
  have h := movingFixedChartRadius_gt_of_commonScale F s hs (hscale i)
  change d < C.fixedChartRadius ∧ d ≤ F.s₀.1 / (4 * C.matrixBound) at h
  have hv' : momentumNorm v < min (F.s₀.1 / (16 * C.matrixBound)) (C.fixedChartRadius / 2) := by
    apply lt_min <;> dsimp [C] at *
    · have hh : F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound) / 4 =
          F.s₀.1 / (16 * (dressedSourceChartControl F.source).matrixBound) := by ring
      rw [← hh]
      linarith [h.2]
    · linarith [h.1]
  exact ⟨F.physicalCutoff_eq_one_near_barePlus z v hv',
    F.physicalCutoff_eq_one_near_bareMinus z v hv'⟩

private theorem witnessMoving_centered_mem_square (k : ℝ × ℝ) :
    physicalTorusChartDifference k (0,0) ∈ momentumSquare := by
  have h (x : ℝ) :
      x - 2 * Real.pi * (⌊(x + Real.pi) / (2 * Real.pi)⌋ : ℤ) ∈ Set.Icc (-Real.pi) Real.pi := by
    let u := (x + Real.pi) / (2 * Real.pi)
    have hp : 0 < 2 * Real.pi := by positivity
    have h₁ := mul_le_mul_of_nonneg_left (Int.floor_le u) hp.le
    have h₂ := mul_lt_mul_of_pos_left (Int.lt_floor_add_one u) hp
    have heq : (2 * Real.pi) * u = x + Real.pi := by dsimp [u]; field_simp
    rw [heq] at h₁ h₂
    change -Real.pi ≤ x - 2 * Real.pi * (⌊u⌋ : ℤ) ∧
      x - 2 * Real.pi * (⌊u⌋ : ℤ) ≤ Real.pi
    constructor <;> nlinarith
  exact ⟨by simpa [physicalTorusChartDifference] using h k.1,
    by simpa [physicalTorusChartDifference] using h k.2⟩

/-- A common bare-symbol sublevel lies in the unit plateau of every chart
above the scale floor. The index may carry several charts for each weight
in the compact set (Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem witnessMoving_symbolSublevel_uniform_of_indexedCharts {ι : Type*}
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (weight : ι → K) (family : ι → DressedDispersionSourceFastFamily)
    (s : ℝ) (hs : 0 < s) (hscale : ∀ i, s ≤ (family i).s₀.1)
    (hμ : ∀ i z, (sourceFastSetup (family i) z).mu =
      kasteleynSymbol (weight i).val.toLiquidHoneycombWeights)
    (hplus : ∀ i, Complex.equivRealProd ((family i).source.chart.p 0) =
      liquidRootPlus (weight i).val.toLiquidHoneycombWeights)
    (hminus : ∀ i, Complex.equivRealProd ((family i).source.chart.p 1) =
      liquidRootMinus (weight i).val.toLiquidHoneycombWeights) :
    ∃ δ > 0, ∀ i z k, ‖(sourceFastSetup (family i) z).mu k‖ < δ →
      physicalDispersionCutoff (sourceFastSetup (family i) z) k = 1 := by
  obtain ⟨d,hd,hplateau⟩ := witnessMoving_barePlateau_uniform family s hs hscale
  obtain ⟨_, _, r, c, e, _, _, _, hc, he, _, _, hlocal, haway⟩ :=
    fatPattern_uniformSimpleZeroBounds K hK
  let δ := min (c * d) e
  refine ⟨δ, lt_min (mul_pos hc hd) he, ?_⟩
  intro i z k hk
  let w := weight i
  let P := sourceFastSetup (family i) z
  let q := physicalTorusChartDifference k (0,0)
  obtain ⟨m,n,hrec⟩ := physicalTorusChartDifference_reconstruct_shell k (0,0)
  have hrec' : k = q + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
    change k = (0 : ℝ × ℝ) + q + _ at hrec
    simpa only [zero_add] using hrec
  change ‖P.mu k‖ < δ at hk
  rw [hrec', P.mu_periodic, show P.mu = _ from hμ i z] at hk
  change ‖normalizedLiquidSymbol w.val q‖ < δ at hk
  change physicalDispersionCutoff P k = 1
  rw [hrec', physicalDispersionCutoff_periodic]
  have hnear : normalizedLiquidRootDistance w.val q < r := by
    by_contra! h
    exact (not_lt_of_ge ((min_le_right (c * d) e).trans
      (haway w.val w.property q (witnessMoving_centered_mem_square k) h))) hk
  rcases min_lt_iff.mp hnear with hp | hm
  · let v := q - normalizedLiquidRoot w.val true
    have hg := hlocal w.val w.property true v hp
    rw [show normalizedLiquidRoot w.val true + v = q by dsimp [v]; abel] at hg
    have hvd : momentumNorm v < d := by
      exact lt_of_mul_lt_mul_left (hg.trans_lt (hk.trans_le (min_le_left _ _))) hc.le
    have h := (hplateau i z v hvd).1
    change physicalDispersionCutoff P (Complex.equivRealProd ((family i).source.chart.p 0) + v) = 1 at h
    rw [hplus i] at h
    change physicalDispersionCutoff P (normalizedLiquidRoot w.val true + v) = 1 at h
    rwa [show normalizedLiquidRoot w.val true + v = q by dsimp [v]; abel] at h
  · let v := q - normalizedLiquidRoot w.val false
    have hg := hlocal w.val w.property false v hm
    rw [show normalizedLiquidRoot w.val false + v = q by dsimp [v]; abel] at hg
    have hvd : momentumNorm v < d := by
      exact lt_of_mul_lt_mul_left (hg.trans_lt (hk.trans_le (min_le_left _ _))) hc.le
    have h := (hplateau i z v hvd).2
    change physicalDispersionCutoff P (Complex.equivRealProd ((family i).source.chart.p 1) + v) = 1 at h
    rw [hminus i] at h
    change physicalDispersionCutoff P (normalizedLiquidRoot w.val false + v) = 1 at h
    rwa [show normalizedLiquidRoot w.val false + v = q by dsimp [v]; abel] at h

/-- The common bare-symbol sublevel for a family indexed by its weights. -/
theorem witnessMoving_symbolSublevel_uniform (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (family : K → DressedDispersionSourceFastFamily)
    (s : ℝ) (hs : 0 < s) (hscale : ∀ w, s ≤ (family w).s₀.1)
    (hμ : ∀ w z, (sourceFastSetup (family w) z).mu = kasteleynSymbol w.val.toLiquidHoneycombWeights)
    (hplus : ∀ w, Complex.equivRealProd ((family w).source.chart.p 0) =
      liquidRootPlus w.val.toLiquidHoneycombWeights)
    (hminus : ∀ w, Complex.equivRealProd ((family w).source.chart.p 1) =
      liquidRootMinus w.val.toLiquidHoneycombWeights) :
    ∃ δ > 0, ∀ w z k, ‖(sourceFastSetup (family w) z).mu k‖ < δ →
      physicalDispersionCutoff (sourceFastSetup (family w) z) k = 1 :=
  witnessMoving_symbolSublevel_uniform_of_indexedCharts K hK id family s hs hscale hμ hplus hminus

end TiltedIsing.Impl.Transfer
