-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceGevrey
public import TiltedIsing.Impl.RG.DressedDispersionFixedSpatialSource
public import TiltedIsing.Impl.RG.DressedDispersionShellDerivation

import Mathlib.Tactic

/-!
# Uniform Gevrey control of a local compensating jet

The cutoff multiplied by the affine compensating jet has common Gevrey-two bounds on the whole
source parameter ball. Compact support of the cutoff controls the affine factor, as in the
rescaled transition-annulus estimate in the proof of Lemma 5.26 [`lem:dressed-dispersion-family`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

private theorem physicalChartParameterNorm_fst_le_local (y : PhysicalChartParameter) :
    ‖y.1‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  have hs : ‖y.1‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖y.2.1‖, sq_nonneg ‖y.2.2‖]
  calc
    ‖y.1‖ = Real.sqrt (‖y.1‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) := Real.sqrt_le_sqrt hs

private theorem physicalChartParameterNorm_snd_fst_le_local (y : PhysicalChartParameter) :
    ‖y.2.1‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  have hs : ‖y.2.1‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.2‖]
  calc
    ‖y.2.1‖ = Real.sqrt (‖y.2.1‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) := Real.sqrt_le_sqrt hs

private theorem physicalChartParameterNorm_snd_snd_le_local (y : PhysicalChartParameter) :
    ‖y.2.2‖ ≤ physicalChartParameterNorm y := by
  unfold physicalChartParameterNorm
  have hs : ‖y.2.2‖ ^ 2 ≤ ‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2 := by
    nlinarith [sq_nonneg ‖y.1‖, sq_nonneg ‖y.2.1‖]
  calc
    ‖y.2.2‖ = Real.sqrt (‖y.2.2‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ ≤ Real.sqrt (‖y.1‖ ^ 2 + ‖y.2.1‖ ^ 2 + ‖y.2.2‖ ^ 2) := Real.sqrt_le_sqrt hs

private theorem productNorm_coordinate_abs_le_local (q : ℝ × ℝ) :
    |q.1| ≤ ‖q‖ ∧ |q.2| ≤ ‖q‖ := by
  constructor
  · simpa [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_left |q.1| |q.2| : |q.1| ≤ max |q.1| |q.2|)
  · simpa [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_right |q.1| |q.2| : |q.2| ≤ max |q.1| |q.2|)

private theorem productNorm_le_momentumNorm_local (q : ℝ × ℝ) : ‖q‖ ≤ momentumNorm q := by
  have h₁ : |q.1| ≤ momentumNorm q := by
    unfold momentumNorm
    calc
      |q.1| = Real.sqrt (q.1 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.2])
  have h₂ : |q.2| ≤ momentumNorm q := by
    unfold momentumNorm
    calc
      |q.2| = Real.sqrt (q.2 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.1])
  simpa [Prod.norm_def, Real.norm_eq_abs] using max_le h₁ h₂

/-- The plus cutoff correction `χ_y J_{y,+}` has one pair of Gevrey-two constants for the whole
source parameter ball. Its support radius is the common support radius supplied by the chart
bounds (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFamilySmall.plusLocalCorrection_uniformGevreyTwo
    (F : DressedDispersionSourceFamilySmall) :
    UniformGevreyTwoFamily (DressedSourceParameter F.s₀.1 F.bStar) ℂ
      (fun y q =>
        (dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q : ℂ) *
          physicalDispersionJetPlus (dressedDispersionSourceFamilySetup F.toSourceFamily y) q) := by
  obtain ⟨A, B, hA, hB, hcutSmooth, hcutBound⟩ := F.adaptedCutoff_uniformGevreyTwo
  let chart := dressedSourceChartControl F.source
  let R₀ := chart.matrixBound * F.s₀.1
  let K := 1 + F.bStar * F.s₀.1 ^ 2 + 2 * F.bStar * F.s₀.1
  have hR₀ : 0 ≤ R₀ := by
    dsimp [R₀]
    exact mul_nonneg chart.matrixBound_pos.le F.s₀.property.le
  have hK : 0 < K := by
    dsimp [K]
    have hb : 0 ≤ F.bStar := F.bStar_pos.le
    have hs : 0 ≤ F.s₀.1 := F.s₀.property.le
    nlinarith [mul_nonneg hb (sq_nonneg F.s₀.1), mul_nonneg hb hs]
  let C := 2 * A * max (K * (1 + R₀)) K
  let S := 4 * max B 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  refine ⟨C, S, hC, hS, ?_, ?_⟩
  · intro y
    let ySource : DressedSourceParameter F.toSourceFamily.s₀.1 F.toSourceFamily.bStar := by
      simpa [DressedDispersionSourceFamilySmall.toSourceFamily] using y
    let P := dressedDispersionSourceFamilySetup F.toSourceFamily ySource
    let J := physicalDispersionJetPlusLinearCLM P
    let c : ℂ := (F.s₀.1 : ℂ) * P.y.1
    have hjet : physicalDispersionJetPlus P = fun q => c + J q := by
      funext q
      simp [J, c, P, ySource, DressedDispersionSourceFamilySmall.toSourceFamily,
        dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
        physicalDispersionJetPlusLinearCLM_apply, physicalDispersionJetPlus]
      ring_nf
    change ContDiff ℝ ∞ (fun q =>
      (dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q : ℂ) *
        physicalDispersionJetPlus P q)
    rw [hjet]
    exact (Complex.ofRealCLM.contDiff.comp (hcutSmooth y)).mul
      (contDiff_const.add J.contDiff)
  · intro y n q
    let ySource : DressedSourceParameter F.toSourceFamily.s₀.1 F.toSourceFamily.bStar := by
      simpa [DressedDispersionSourceFamilySmall.toSourceFamily] using y
    let P := dressedDispersionSourceFamilySetup F.toSourceFamily ySource
    let fR : ℝ × ℝ → ℝ := fun z =>
      dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 z
    let f : ℝ × ℝ → ℂ := fun z => (fR z : ℂ)
    let g : ℝ × ℝ → ℂ := physicalDispersionJetPlus P
    let J := physicalDispersionJetPlusLinearCLM P
    let c : ℂ := (F.s₀.1 : ℂ) * P.y.1
    have hlinearCoeffNonneg : 0 ≤ 2 * F.bStar * F.s₀.1 := by
      exact mul_nonneg (mul_nonneg (by norm_num) F.bStar_pos.le) F.s₀.property.le
    have hscaleNonneg : 0 ≤ F.bStar * F.s₀.1 :=
      mul_nonneg F.bStar_pos.le F.s₀.property.le
    have hcutSm : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (hcutSmooth y)
    have hcutDeriv : ∀ n q,
        ‖iteratedFDeriv ℝ n f q‖ ≤ A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      intro n q
      have hcomp := Complex.ofRealCLM.iteratedFDeriv_comp_left (x := q)
        ((hcutSmooth y).contDiffAt.of_le (by simp : (n : ℕ∞ω) ≤ ∞)) le_rfl
      change ‖iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ fR) q‖ ≤ _
      rw [hcomp]
      exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (by simpa [Complex.ofRealCLM_norm] using hcutBound y n q)
    have hyNorm : physicalChartParameterNorm ySource.1 ≤ F.bStar * F.s₀.1 := ySource.2
    have hy0 : ‖ySource.1.1‖ ≤ F.bStar * F.s₀.1 :=
      (physicalChartParameterNorm_fst_le_local ySource.1).trans hyNorm
    have hy21 : ‖ySource.1.2.1‖ ≤ F.bStar * F.s₀.1 :=
      (physicalChartParameterNorm_snd_fst_le_local ySource.1).trans hyNorm
    have hy22 : ‖ySource.1.2.2‖ ≤ F.bStar * F.s₀.1 :=
      (physicalChartParameterNorm_snd_snd_le_local ySource.1).trans hyNorm
    have hconst : ‖c‖ ≤ F.bStar * F.s₀.1 ^ 2 := by
      have hc : c = (F.s₀.1 : ℂ) * ySource.1.1 := by
        simp [c, P, ySource, DressedDispersionSourceFamilySmall.toSourceFamily,
          dressedDispersionSourceFamilySetup, dressedSourceSetupAt]
      have hs0norm : ‖(F.s₀.1 : ℂ)‖ = F.s₀.1 := by
        simpa [abs_of_pos F.s₀.property] using (RCLike.norm_ofReal F.s₀.1)
      rw [hc, Complex.norm_mul, hs0norm]
      calc
        F.s₀.1 * ‖ySource.1.1‖ ≤ F.s₀.1 * (F.bStar * F.s₀.1) :=
          mul_le_mul_of_nonneg_left hy0 F.s₀.property.le
        _ = F.bStar * F.s₀.1 ^ 2 := by ring
    have hlineProd : ∀ z, ‖J z‖ ≤ (2 * F.bStar * F.s₀.1) * ‖z‖ := by
      intro z
      have hz := productNorm_coordinate_abs_le_local z
      have hcoeff1 : ‖ySource.1.2.1‖ ≤ F.bStar * F.s₀.1 := hy21
      have hcoeff2 : ‖ySource.1.2.2‖ ≤ F.bStar * F.s₀.1 := hy22
      have hcoeff1P : ‖P.y.2.1‖ ≤ F.bStar * F.s₀.1 := by
        simpa [P, ySource, DressedDispersionSourceFamilySmall.toSourceFamily,
          dressedDispersionSourceFamilySetup, dressedSourceSetupAt] using hy21
      have hcoeff2P : ‖P.y.2.2‖ ≤ F.bStar * F.s₀.1 := by
        simpa [P, ySource, DressedDispersionSourceFamilySmall.toSourceFamily,
          dressedDispersionSourceFamilySetup, dressedSourceSetupAt] using hy22
      have hformula : J z = P.y.2.1 * (z.1 : ℂ) + P.y.2.2 * (z.2 : ℂ) := by
        simpa [J] using physicalDispersionJetPlusLinearCLM_apply P z
      rw [hformula]
      calc
        ‖P.y.2.1 * (z.1 : ℂ) + P.y.2.2 * (z.2 : ℂ)‖ ≤
            ‖P.y.2.1 * (z.1 : ℂ)‖ + ‖P.y.2.2 * (z.2 : ℂ)‖ := norm_add_le _ _
        _ = ‖P.y.2.1‖ * |z.1| + ‖P.y.2.2‖ * |z.2| := by
          simp [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (F.bStar * F.s₀.1) * ‖z‖ +
            (F.bStar * F.s₀.1) * ‖z‖ := by
          exact add_le_add
            (mul_le_mul hcoeff1P hz.1 (abs_nonneg _) hscaleNonneg)
            (mul_le_mul hcoeff2P hz.2 (abs_nonneg _) hscaleNonneg)
        _ = (2 * F.bStar * F.s₀.1) * ‖z‖ := by ring
    have hJnorm : ‖J‖ ≤ 2 * F.bStar * F.s₀.1 :=
      J.opNorm_le_bound hlinearCoeffNonneg hlineProd
    have hjet : g = fun z => c + J z := by
      funext z
      simp [g, c, J, P, ySource, DressedDispersionSourceFamilySmall.toSourceFamily,
        dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
        physicalDispersionJetPlusLinearCLM_apply, physicalDispersionJetPlus]
      ring_nf
    have hgSmooth : ContDiff ℝ ∞ g := by
      rw [hjet]
      exact contDiff_const.add J.contDiff
    have hg0 : ∀ z, ‖g z‖ ≤ K * (1 + momentumNorm z) := by
      intro z
      have hnorm : ‖z‖ ≤ momentumNorm z := productNorm_le_momentumNorm_local z
      have hmom := momentumNorm_nonneg z
      rw [hjet]
      calc
        ‖c + J z‖ ≤ ‖c‖ + ‖J z‖ := norm_add_le _ _
        _ ≤ F.bStar * F.s₀.1 ^ 2 +
            (2 * F.bStar * F.s₀.1) * momentumNorm z := by
          exact add_le_add hconst
            ((hlineProd z).trans (mul_le_mul_of_nonneg_left hnorm
              hlinearCoeffNonneg))
        _ ≤ K * (1 + momentumNorm z) := by
          dsimp [K]
          have ha : 0 ≤ F.bStar * F.s₀.1 ^ 2 :=
            mul_nonneg F.bStar_pos.le (sq_nonneg F.s₀.1)
          have hm := momentumNorm_nonneg z
          have ham : 0 ≤ (F.bStar * F.s₀.1 ^ 2) * momentumNorm z :=
            mul_nonneg ha hm
          nlinarith
    have hg1 : ∀ z, ‖iteratedFDeriv ℝ 1 g z‖ ≤ K := by
      intro z
      rw [norm_iteratedFDeriv_one]
      have hderiv : fderiv ℝ g z = J := by
        have h := ((J.hasFDerivAt (x := z)).const_add c).fderiv
        simpa [hjet] using h
      rw [hderiv]
      dsimp [K]
      have ha : 0 ≤ F.bStar * F.s₀.1 ^ 2 :=
        mul_nonneg F.bStar_pos.le (sq_nonneg F.s₀.1)
      nlinarith [hJnorm, hlinearCoeffNonneg, ha]
    have hg2 : ∀ m, 1 < m → ∀ z, iteratedFDeriv ℝ m g z = 0 := by
      intro m hm z
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have hr : r ≠ 0 := by omega
      have hderiv : fderiv ℝ g = fun _ => J := by
        funext z
        have h := ((J.hasFDerivAt (x := z)).const_add c).fderiv
        simpa [hjet] using h
      rw [iteratedFDeriv_succ_eq_comp_right, hderiv]
      simp [iteratedFDeriv_const_of_ne hr]
    have hzero : ∀ z, R₀ < momentumNorm z → f z = 0 := by
      intro z hz
      by_contra hnonzero
      have hs₀Chart : F.s₀.1 ≤ chart.scaleBound := by
        calc
          F.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := F.s₀_small
          _ ≤ dressedSourceContinuityEpsilon F.source :=
            (dressedDispersionSourceSmallScale_spec F.source).2.1
          _ ≤ dressedSourceChartEpsilon F.source :=
            (dressedSourceContinuityEpsilon_spec F.source).2.1
          _ = chart.scaleBound := rfl
      have hbChart : F.bStar ≤ chart.scaleBound := by
        calc
          F.bStar ≤ dressedDispersionSourceSmallScale F.source := F.bStar_small
          _ ≤ dressedSourceContinuityEpsilon F.source :=
            (dressedDispersionSourceSmallScale_spec F.source).2.1
          _ ≤ dressedSourceChartEpsilon F.source :=
            (dressedSourceContinuityEpsilon_spec F.source).2.1
          _ = chart.scaleBound := rfl
      have hchartCut :
          dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 z ≠ 0 := by
        simpa [f, fR] using hnonzero
      have hsupp := chart.plusSupport F.s₀.1 F.s₀.property hs₀Chart
        F.bStar F.bStar_pos hbChart y.1 y.2 z hchartCut
      dsimp [R₀] at hz
      exact (not_lt_of_ge hsupp) hz
    have hprod := isGevreyTwo_mul_of_supported_affine_explicit hcutSm A B hA hB hcutDeriv
      hgSmooth K R₀ hK hR₀ hg0 hg1 hg2 hzero
    have hfun : (fun z => f z * g z) = (fun z =>
        (dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 z : ℂ) *
          physicalDispersionJetPlus
            (dressedDispersionSourceFamilySetup F.toSourceFamily y) z) := by
      funext z
      simp [f, fR, g, P, ySource, DressedDispersionSourceFamilySmall.toSourceFamily,
        dressedDispersionSourceFamilySetup, dressedSourceSetupAt]
    rw [hfun] at hprod
    simpa [C, S, K, R₀, chart] using hprod.2 n q

/-- The local plus cutoff correction depends continuously on the source parameter at each fixed
local displacement (§5.4.3 [`sec:physical-matching`]). -/
theorem DressedDispersionSourceFamilySmall.plusLocalCorrection_parameterContinuous
    (F : DressedDispersionSourceFamilySmall) (q : ℝ × ℝ) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      (dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q : ℂ) *
        physicalDispersionJetPlus (dressedDispersionSourceFamilySetup F.toSourceFamily y) q := by
  have hcut0 := dressedDispersionSourceFamily_adaptedCutoff_continuous
    F.toSourceFamily q
  have hcut : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q := by
    have hcut1 : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
        physicalDispersionAdaptedCutoff
          (dressedDispersionSourceFamilySetup F.toSourceFamily y) q := by
      convert hcut0 using 1 <;> rfl
    apply hcut1.congr
    intro y
    simpa [DressedDispersionSourceFamilySmall.toSourceFamily] using
      dressedDispersionSourceFamilySetup_cutoff_eq F.toSourceFamily y q
  have hjet : Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      physicalDispersionJetPlus (dressedDispersionSourceFamilySetup F.toSourceFamily y) q := by
    change Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      (F.s₀.1 : ℂ) * y.1.1 + y.1.2.1 * (q.1 : ℂ) + y.1.2.2 * (q.2 : ℂ)
    fun_prop
  exact (Complex.ofRealCLM.continuous.comp hcut).mul hjet

/-!
## Uniform local correction Gevrey control (helper, not the fixed-spatial node)

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.plusLocalCorrection_uniformGevreyTwo
    (F : DressedDispersionSourceFamilySmall) :
    UniformGevreyTwoFamily (DressedSourceParameter F.s₀.1 F.bStar) ℂ
      (fun y q =>
        (dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q : ℂ) *
          physicalDispersionJetPlus (dressedDispersionSourceFamilySetup F.toSourceFamily y) q)
```

* The bare cutoff Gevrey hypothesis is `F.source.cutoffGevreyTwo` (§5.4.1 [`sec:infrared-scales`]); the
  uniform precomposition constants come from the chart-matrix bound (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
* The moving parameter quantifier is `y : DressedSourceParameter F.s₀.1 F.bStar` (§5.4.3 [`sec:physical-matching`]).
* The plus affine compensating jet is `physicalDispersionJetPlus` (eq. (5.21) [`eq:physical-dispersion`]).
* Its support-controlled Gevrey product estimate uses the common support radius in the chart
  bounds and the source cutoff support (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
* The shared constants and all derivative orders are the fields of
  `UniformGevreyTwoFamily`.

This helper establishes regularity of one local correction. It does not assert the graph node,
which concerns the globally periodic dressed dispersion and fixed-spatial covariance elements.
-/

/-!
## Local correction parameter continuity (helper, not the fixed-spatial node)

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFamilySmall.plusLocalCorrection_parameterContinuous
    (F : DressedDispersionSourceFamilySmall) (q : ℝ × ℝ) :
    Continuous fun y : DressedSourceParameter F.s₀.1 F.bStar =>
      (dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q : ℂ) *
        physicalDispersionJetPlus (dressedDispersionSourceFamilySetup F.toSourceFamily y) q
```

* The moving chart parameter `y` and fixed local displacement `q` correspond to §5.4.3 [`sec:physical-matching`].
* Continuity of the adapted cutoff follows from the moving differential and the bare cutoff
  regularity (§5.4.3 [`sec:physical-matching`]).
* Continuity of the affine jet follows from its formula at eq. (5.21) [`eq:physical-dispersion`].
-/

end TiltedIsing.Impl.RG

