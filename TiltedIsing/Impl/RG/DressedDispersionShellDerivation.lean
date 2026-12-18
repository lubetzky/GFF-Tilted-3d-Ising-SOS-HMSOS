-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFixedSpatialSource

import Mathlib.Tactic

/-!
# Local physical formulas for the dressed dispersion

This module derives the local chart identity for the source-defined periodic dispersion. The
identity is an input for constructing simple-zero data and a common Taylor radius from the bare
source hypotheses (§5.4.3 [`sec:physical-matching`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter

private theorem productNorm_le_momentumNorm_shell (q : ℝ × ℝ) :
    ‖q‖ ≤ momentumNorm q := by
  have h₁ : |q.1| ≤ momentumNorm q := by
    have h : q.1 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by nlinarith [sq_nonneg q.2]
    unfold momentumNorm
    calc
      |q.1| = Real.sqrt (q.1 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_le_sqrt h
  have h₂ : |q.2| ≤ momentumNorm q := by
    have h : q.2 ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2 := by nlinarith [sq_nonneg q.1]
    unfold momentumNorm
    calc
      |q.2| = Real.sqrt (q.2 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_le_sqrt h
  have hmax : max |q.1| |q.2| ≤ momentumNorm q := max_le h₁ h₂
  simpa [Prod.norm_def, Real.norm_eq_abs] using hmax

private theorem momentumNorm_le_two_productNorm_shell (q : ℝ × ℝ) :
    momentumNorm q ≤ 2 * ‖q‖ := by
  have h₁ : |q.1| ≤ ‖q‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_left |q.1| |q.2| : |q.1| ≤ max |q.1| |q.2|)
  have h₂ : |q.2| ≤ ‖q‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_right |q.1| |q.2| : |q.2| ≤ max |q.1| |q.2|)
  have hs : q.1 ^ 2 + q.2 ^ 2 ≤ (2 * ‖q‖) ^ 2 := by
    have h₁' : (|q.1|) ^ 2 ≤ ‖q‖ ^ 2 :=
      (sq_le_sq₀ (abs_nonneg q.1) (norm_nonneg q)).2 h₁
    have h₂' : (|q.2|) ^ 2 ≤ ‖q‖ ^ 2 :=
      (sq_le_sq₀ (abs_nonneg q.2) (norm_nonneg q)).2 h₂
    have hsum : (|q.1|) ^ 2 + (|q.2|) ^ 2 ≤ 2 * ‖q‖ ^ 2 := by nlinarith
    simpa [sq_abs] using (le_trans hsum (by nlinarith [sq_nonneg (‖q‖ - 0)] :
      2 * ‖q‖ ^ 2 ≤ (2 * ‖q‖) ^ 2))
  unfold momentumNorm
  calc
    Real.sqrt (q.1 ^ 2 + q.2 ^ 2) ≤ Real.sqrt ((2 * ‖q‖) ^ 2) := Real.sqrt_le_sqrt hs
    _ = 2 * ‖q‖ := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg]; positivity

private theorem momentumNorm_firstCoord_abs_le_shell (q : ℝ × ℝ) :
    |q.1| ≤ momentumNorm q := by
  exact (show |q.1| ≤ ‖q‖ from by
    simpa [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_left |q.1| |q.2| : |q.1| ≤ max |q.1| |q.2|)).trans
        (productNorm_le_momentumNorm_shell q)

private theorem momentumNorm_secondCoord_abs_le_shell (q : ℝ × ℝ) :
    |q.2| ≤ momentumNorm q := by
  exact (show |q.2| ≤ ‖q‖ from by
    simpa [Prod.norm_def, Real.norm_eq_abs] using
      (le_max_right |q.1| |q.2| : |q.2| ≤ max |q.1| |q.2|)).trans
        (productNorm_le_momentumNorm_shell q)

private theorem dressedDispersionFamilyMinusAdaptedCutoff_eq_plus_shell
    (B : DressedDispersionFamilyChartData) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) (q : ℝ × ℝ) :
    dressedDispersionFamilyMinusAdaptedCutoff B s₀ y q =
      dressedDispersionFamilyAdaptedCutoff B s₀ y q := by
  let ell := dressedDispersionFamilyChartCoefficient B s₀ y
  let plus := dressedChartMatrixApply (dressedChartCoordinateMatrix ell) q
  let minus := dressedChartMatrixApply
    (dressedChartCoordinateMatrix (-star ell.1, -star ell.2)) q
  have hminus : minus = (-plus.1, plus.2) := by
    ext <;> simp [minus, plus, dressedChartMatrixApply, dressedChartCoordinateMatrix,
      Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] <;> ring
  have hnorm : momentumNorm (minus.1 / s₀.1, minus.2 / s₀.1) =
      momentumNorm (plus.1 / s₀.1, plus.2 / s₀.1) := by
    rw [hminus]
    unfold momentumNorm
    congr 1 <;> ring
  unfold dressedDispersionFamilyMinusAdaptedCutoff dressedDispersionFamilyAdaptedCutoff
  simpa [ell, plus, minus, dressedDispersionFamilyCoordinateMatrix,
    dressedDispersionFamilyChartCoefficient, dressedChartCoordinateMatrix] using
      B.chi_radial (minus.1 / s₀.1, minus.2 / s₀.1)
        (plus.1 / s₀.1, plus.2 / s₀.1) hnorm

private theorem dressedDispersionFamilyFixedTorusChart_addPeriod_iff_shell
    (B : DressedDispersionFamilyChartData) (ω : Fin 2) (ρ : ℝ)
    (k : ℝ × ℝ) (m n : ℤ) :
    k + dressedDispersionFamilyPeriod m n ∈
        dressedDispersionFamilyFixedTorusChart B ω ρ ↔
      k ∈ dressedDispersionFamilyFixedTorusChart B ω ρ := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a - m, b - n, ?_⟩
    change momentumNorm (k + dressedDispersionFamilyPeriod m n -
      Complex.equivRealProd (B.p ω) - dressedDispersionFamilyPeriod a b) < ρ at h
    change momentumNorm (k - Complex.equivRealProd (B.p ω) -
      dressedDispersionFamilyPeriod (a - m) (b - n)) < ρ
    have heq : k - Complex.equivRealProd (B.p ω) -
        dressedDispersionFamilyPeriod (a - m) (b - n) =
      k + dressedDispersionFamilyPeriod m n - Complex.equivRealProd (B.p ω) -
        dressedDispersionFamilyPeriod a b := by
      ext <;> simp [dressedDispersionFamilyPeriod, Int.cast_sub] <;> ring
    rw [heq]
    exact h
  · rintro ⟨a, b, h⟩
    refine ⟨a + m, b + n, ?_⟩
    change momentumNorm (k + dressedDispersionFamilyPeriod m n -
      Complex.equivRealProd (B.p ω) - dressedDispersionFamilyPeriod (a + m) (b + n)) < ρ
    change momentumNorm (k - Complex.equivRealProd (B.p ω) -
      dressedDispersionFamilyPeriod a b) < ρ at h
    have heq : k + dressedDispersionFamilyPeriod m n -
        Complex.equivRealProd (B.p ω) - dressedDispersionFamilyPeriod (a + m) (b + n) =
      k - Complex.equivRealProd (B.p ω) - dressedDispersionFamilyPeriod a b := by
      ext <;> simp [dressedDispersionFamilyPeriod, Int.cast_add] <;> ring
    rw [heq]
    exact h

/-- The chosen torus representative reconstructs the original point up to one period. -/
theorem physicalTorusChartDifference_reconstruct_shell (k p : ℝ × ℝ) :
    ∃ m n : ℤ, k = p + physicalTorusChartDifference k p +
      (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
  let m : ℤ := ⌊(k.1 - p.1 + Real.pi) / (2 * Real.pi)⌋
  let n : ℤ := ⌊(k.2 - p.2 + Real.pi) / (2 * Real.pi)⌋
  refine ⟨m, n, ?_⟩
  ext <;> simp [m, n, physicalTorusChartDifference] <;> ring

/-- Inside the centered fundamental square, wrapping preserves the ordinary displacement. -/
theorem physicalTorusChartDifference_add_interior_shell
    (p q : ℝ × ℝ)
    (h₁ : -Real.pi < q.1) (h₁' : q.1 < Real.pi)
    (h₂ : -Real.pi < q.2) (h₂' : q.2 < Real.pi) :
    physicalTorusChartDifference (p + q) p = q := by
  exact physicalTorusChartDifference_add_interior_source p q h₁ h₁' h₂ h₂'

/-- The physical adapted cutoff is one on a common ball around each moving plus center. The
radius follows from the shared upper bound on the chart matrices (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceFamilySmall.plusCutoff_one_nearCenter
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ)
    (hq : momentumNorm q ≤ min 1
      (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound))) :
    physicalDispersionAdaptedCutoff
        (dressedDispersionSourceFamilySetup F.toSourceFamily y) q = 1 := by
  let C := dressedSourceChartControl F.source
  let M := dressedDispersionFamilyCoordinateMatrix F.source.chart F.s₀ y.1
  let Aq := dressedChartMatrixApply M q
  have hsmall := dressedDispersionSourceSmallScale_spec F.source
  have hε := dressedSourceContinuityEpsilon_spec F.source
  have hs₀Chart : F.s₀.1 ≤ C.scaleBound := by
    calc
      F.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := F.s₀_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hbChart : F.bStar ≤ C.scaleBound := by
    calc
      F.bStar ≤ dressedDispersionSourceSmallScale F.source := F.bStar_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hentries : ∀ i j, |M i j| ≤ C.matrixBound := by
    intro i j
    exact C.coordinateEntriesBound F.s₀.1 F.s₀.property hs₀Chart
      F.bStar F.bStar_pos hbChart y.1 y.2 i j
  have hmatrix := dressedChartMatrixApplyCLM_opNorm_le M C.matrixBound
    (le_of_lt C.matrixBound_pos) hentries
  have hAq : momentumNorm Aq ≤ 4 * C.matrixBound * momentumNorm q := by
    calc
      momentumNorm Aq ≤ 2 * ‖Aq‖ := momentumNorm_le_two_productNorm_shell Aq
      _ = 2 * ‖dressedChartMatrixApplyCLM M q‖ := by
        rw [dressedChartMatrixApplyCLM_apply]
      _ ≤ 2 * (‖dressedChartMatrixApplyCLM M‖ * ‖q‖) := by
        exact mul_le_mul_of_nonneg_left
          ((dressedChartMatrixApplyCLM M).le_opNorm q) (by norm_num)
      _ ≤ 2 * (2 * C.matrixBound * momentumNorm q) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hmatrix (productNorm_le_momentumNorm_shell q)
          (norm_nonneg q)
          (mul_nonneg (by norm_num) (le_of_lt C.matrixBound_pos))
      _ = 4 * C.matrixBound * momentumNorm q := by ring
  have hscale : momentumNorm q ≤ F.s₀.1 / (4 * C.matrixBound) :=
    hq.trans (min_le_right _ _)
  have hAq_le : momentumNorm Aq ≤ F.s₀.1 := by
    calc
      momentumNorm Aq ≤ 4 * C.matrixBound * momentumNorm q := hAq
      _ ≤ 4 * C.matrixBound * (F.s₀.1 / (4 * C.matrixBound)) :=
        mul_le_mul_of_nonneg_left hscale
          (mul_nonneg (by norm_num) (le_of_lt C.matrixBound_pos))
      _ = F.s₀.1 := mul_div_cancel₀ F.s₀.1
        (ne_of_gt (mul_pos (by norm_num) C.matrixBound_pos))
  have hnormScaled : momentumNorm (Aq.1 / F.s₀.1, Aq.2 / F.s₀.1) ≤ 1 := by
    rw [momentumNorm_div Aq F.s₀.1 F.s₀.property]
    exact (div_le_one F.s₀.property).2 hAq_le
  rw [dressedDispersionSourceFamilySetup_cutoff_eq F.toSourceFamily y q]
  unfold dressedDispersionFamilyAdaptedCutoff
  simpa [DressedDispersionSourceFamilySmall.toSourceFamily, M, Aq, div_eq_mul_inv] using
    F.source.chart.chi_one (Aq.1 / F.s₀.1, Aq.2 / F.s₀.1) hnormScaled

/-- In a uniform neighborhood of the moving plus center, the physical dressed symbol is the
bare symbol minus its plus jet. The other chart subtraction vanishes by disjoint support
(eq. (5.21) [`eq:physical-dispersion`]). -/
theorem DressedDispersionSourceFamilySmall.plus_localFormula
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ)
    (hq : momentumNorm q < min 1
      (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound))) :
    physicalDressedDispersion (dressedDispersionSourceFamilySetup F.toSourceFamily y)
      (physicalDispersionPlusCenter (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q) =
        (dressedDispersionSourceFamilySetup F.toSourceFamily y).mu
          (physicalDispersionPlusCenter (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q) -
          physicalDispersionJetPlus
            (dressedDispersionSourceFamilySetup F.toSourceFamily y) q := by
  let P := dressedDispersionSourceFamilySetup F.toSourceFamily y
  let C := dressedSourceChartControl F.source
  let centerPlus := physicalDispersionPlusCenter P
  let centerMinus := physicalDispersionMinusCenter P
  let k := centerPlus + q
  let qMinus := physicalTorusChartDifference k centerMinus
  have hqle : momentumNorm q ≤
      min 1 (F.s₀.1 / (4 * C.matrixBound)) := le_of_lt hq
  have hqnorm : momentumNorm q < 1 := hq.trans_le (min_le_left _ _)
  have hq₁ : -Real.pi < q.1 ∧ q.1 < Real.pi := by
    have habs : |q.1| < Real.pi := by
      calc
        |q.1| ≤ momentumNorm q := momentumNorm_firstCoord_abs_le_shell q
        _ < 1 := hqnorm
        _ < Real.pi := by nlinarith [Real.pi_gt_three]
    exact abs_lt.mp habs
  have hq₂ : -Real.pi < q.2 ∧ q.2 < Real.pi := by
    have habs : |q.2| < Real.pi := by
      calc
        |q.2| ≤ momentumNorm q := momentumNorm_secondCoord_abs_le_shell q
        _ < 1 := hqnorm
        _ < Real.pi := by nlinarith [Real.pi_gt_three]
    exact abs_lt.mp habs
  have hplusTau : physicalTorusChartDifference k centerPlus = q := by
    exact physicalTorusChartDifference_add_interior_shell centerPlus q
      hq₁.1 hq₁.2 hq₂.1 hq₂.2
  have hplusCut : physicalDispersionAdaptedCutoff P
      (physicalTorusChartDifference k centerPlus) = 1 := by
    rw [hplusTau]
    exact F.plusCutoff_one_nearCenter y q hqle
  have hcenters :
      centerPlus = Complex.equivRealProd
          (dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1) ∧
        centerMinus = Complex.equivRealProd
          (-dressedDispersionFamilyChartPoint F.source.chart F.s₀ y.1) := by
    simp [DressedDispersionSourceFamilySmall.toSourceFamily,
      centerPlus, centerMinus, P, physicalDispersionPlusCenter,
      physicalDispersionMinusCenter, physicalDispersionPoint,
      physicalDispersionPlusPoint, dressedDispersionSourceFamilySetup,
      dressedSourceSetupAt, dressedDispersionFamilyChartPoint, Complex.equivRealProd]
  have hsetupCut (z : ℝ × ℝ) : physicalDispersionAdaptedCutoff P z =
      dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 z := by
    simpa [P, DressedDispersionSourceFamilySmall.toSourceFamily] using
      dressedDispersionSourceFamilySetup_cutoff_eq F.toSourceFamily y z
  have hsmall := dressedDispersionSourceSmallScale_spec F.source
  have hε := dressedSourceContinuityEpsilon_spec F.source
  have hs₀Chart : F.s₀.1 ≤ C.scaleBound := by
    calc
      F.s₀.1 ≤ dressedDispersionSourceSmallScale F.source := F.s₀_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hbChart : F.bStar ≤ C.scaleBound := by
    calc
      F.bStar ≤ dressedDispersionSourceSmallScale F.source := F.bStar_small
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := hε.2.1
      _ = C.scaleBound := rfl
  have hplusNonzero : dressedDispersionFamilyAdaptedCutoff F.source.chart F.s₀ y.1 q ≠ 0 := by
    rw [← hsetupCut q]
    exact ne_of_gt (by rw [F.plusCutoff_one_nearCenter y q hqle]; norm_num)
  have hplusChart := C.plusSupportInFixedChart F.s₀.1 F.s₀.property hs₀Chart
    F.bStar F.bStar_pos hbChart y.1 y.2 q hplusNonzero
  have hkPlus : k ∈ dressedDispersionFamilyFixedTorusChart F.source.chart 0
      C.fixedChartRadius := by
    simpa [k, centerPlus, hcenters.1] using hplusChart
  have hminusCut : physicalDispersionAdaptedCutoff P qMinus = 0 := by
    by_contra hnonzero
    have hminusChartCut :
        dressedDispersionFamilyMinusAdaptedCutoff F.source.chart F.s₀ y.1 qMinus ≠ 0 := by
      rw [dressedDispersionFamilyMinusAdaptedCutoff_eq_plus_shell]
      rw [← hsetupCut qMinus]
      exact hnonzero
    have hminusChart := C.minusSupportInFixedChart F.s₀.1 F.s₀.property hs₀Chart
      F.bStar F.bStar_pos hbChart y.1 y.2 qMinus hminusChartCut
    have hkMinusBase : centerMinus + qMinus ∈
        dressedDispersionFamilyFixedTorusChart F.source.chart 1 C.fixedChartRadius := by
      simpa [centerMinus, hcenters.2] using hminusChart
    obtain ⟨m, n, hrec⟩ := physicalTorusChartDifference_reconstruct_shell k centerMinus
    have hrec' : k = centerMinus + qMinus +
        dressedDispersionFamilyPeriod m n := by
      simpa [qMinus, dressedDispersionFamilyPeriod] using hrec
    have hkMinus : k ∈ dressedDispersionFamilyFixedTorusChart F.source.chart 1
        C.fixedChartRadius := by
      rw [hrec']
      exact (dressedDispersionFamilyFixedTorusChart_addPeriod_iff_shell F.source.chart 1
        C.fixedChartRadius (centerMinus + qMinus) m n).2 hkMinusBase
    exact (Set.disjoint_left.mp C.fixedChartsDisjoint) hkPlus hkMinus
  change P.mu k -
      (physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k centerPlus) : ℂ) *
        physicalDispersionJetPlus P (physicalTorusChartDifference k centerPlus) -
      (physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k centerMinus) : ℂ) *
        physicalDispersionJetMinus P (physicalTorusChartDifference k centerMinus) =
      P.mu k - physicalDispersionJetPlus P q
  rw [hplusCut, hminusCut]
  rw [hplusTau]
  simp [k, P]

/-- Continuous linear map for the physical plus linearization. -/
noncomputable def physicalDispersionLinearPlusCLM (P : PhysicalDispersionSetup) :
    (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (dressedChartMatrixApplyCLM
      (dressedChartCoordinateMatrix (physicalDispersionLinearCoefficient P)))

/-- Continuous linear map for the linear part of the plus compensating jet. -/
noncomputable def physicalDispersionJetPlusLinearCLM (P : PhysicalDispersionSetup) :
    (ℝ × ℝ) →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (dressedChartMatrixApplyCLM (dressedChartCoordinateMatrix P.y.2))

/-- The chart matrix map is the source's complex plus linearization. -/
theorem physicalDispersionLinearPlusCLM_apply
    (P : PhysicalDispersionSetup) (q : ℝ × ℝ) :
    physicalDispersionLinearPlusCLM P q = physicalDispersionLinearPlus P q := by
  apply Complex.equivRealProdCLM.injective
  simp [physicalDispersionLinearPlusCLM, physicalDispersionLinearPlus,
    physicalDispersionCoordinateMap, dressedChartCoordinateMatrix,
    dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail,
    Complex.mul_re, Complex.mul_im]
  rw [dressedChartMatrixApplyCLM_apply]
  simp [dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

/-- The jet's continuous linear part acts by the two source coefficients. -/
theorem physicalDispersionJetPlusLinearCLM_apply
    (P : PhysicalDispersionSetup) (q : ℝ × ℝ) :
    physicalDispersionJetPlusLinearCLM P q =
      P.y.2.1 * (q.1 : ℂ) + P.y.2.2 * (q.2 : ℂ) := by
  apply Complex.equivRealProdCLM.injective
  simp [physicalDispersionJetPlusLinearCLM, dressedChartCoordinateMatrix,
    dressedChartMatrixApply, Matrix.mulVec,
    Matrix.vecHead, Matrix.vecTail, Complex.mul_re, Complex.mul_im]
  rw [dressedChartMatrixApplyCLM_apply]
  simp [dressedChartMatrixApply, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

private theorem physicalDispersionPlusCenter_complex (P : PhysicalDispersionSetup) :
    physicalPlaneToComplex (physicalDispersionPlusCenter P) =
      physicalDispersionPlusPoint P := by
  simp [physicalPlaneToComplex, physicalDispersionPlusCenter,
    physicalDispersionPoint, physicalDispersionPlusPoint, Complex.equivRealProd]

/-- At the moving plus center, the derivative of the physical dressed symbol is the physical
plus linearization (§5.4.3 [`sec:physical-matching`]). -/
theorem DressedDispersionSourceFamilySmall.plus_hasFDerivAt
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    HasFDerivAt
      (physicalDressedDispersion (dressedDispersionSourceFamilySetup F.toSourceFamily y))
      (physicalDispersionLinearPlusCLM
        (dressedDispersionSourceFamilySetup F.toSourceFamily y))
      (physicalDispersionPlusCenter
        (dressedDispersionSourceFamilySetup F.toSourceFamily y)) := by
  let P := dressedDispersionSourceFamilySetup F.toSourceFamily y
  let c := physicalDispersionPlusCenter P
  let p := physicalDispersionPlusPoint P
  let T : (ℝ × ℝ) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  let J := physicalDispersionJetPlusLinearCLM P
  let H : ℝ × ℝ → ℂ := fun q => P.mu (c + q) - physicalDispersionJetPlus P q
  have hcenter : physicalPlaneToComplex c = p := by
    exact physicalDispersionPlusCenter_complex P
  have hT : ∀ q, T q = physicalPlaneToComplex q := by
    intro q
    simp [T, physicalPlaneToComplex, Complex.equivRealProdCLM_symm_apply]
  have hT0 : HasFDerivAt (fun q : ℝ × ℝ => T q) T (0 : ℝ × ℝ) :=
    T.hasFDerivAt
  have harg : HasFDerivAt
      (fun q : ℝ × ℝ => physicalPlaneToComplex (c + q)) T 0 := by
    have h := hT0.const_add (physicalPlaneToComplex c)
    have hfun : (fun q : ℝ × ℝ => physicalPlaneToComplex (c + q)) =
        fun q => T q + physicalPlaneToComplex c := by
      funext q
      have hadd : physicalPlaneToComplex (c + q) =
          physicalPlaneToComplex c + physicalPlaneToComplex q := by
        simp [physicalPlaneToComplex]
        ring
      rw [hadd, hT q]
      exact add_comm _ _
    have h' : HasFDerivAt (fun q : ℝ × ℝ => T q + physicalPlaneToComplex c) T 0 := by
      convert h using 1
      funext q
      exact add_comm _ _
    simpa only [hfun] using h'
  have hD : HasFDerivAt P.D.μ (fderiv ℝ P.D.μ p) p :=
    (P.D.smooth.differentiable (by simp) p).hasFDerivAt
  have hDcenter : HasFDerivAt P.D.μ (fderiv ℝ P.D.μ p)
      (physicalPlaneToComplex c) := by
    simpa [hcenter] using hD
  have hDzero : HasFDerivAt P.D.μ (fderiv ℝ P.D.μ p)
      (physicalPlaneToComplex (c + (0 : ℝ × ℝ))) := by
    simpa using hDcenter
  have hmu : HasFDerivAt (fun q : ℝ × ℝ => P.mu (c + q))
      ((fderiv ℝ P.D.μ p).comp T) 0 := by
    have hcomp := hDzero.comp 0 harg
    convert hcomp using 1 <;> ext q <;> simp [Function.comp_def, P.mu_eq]
  have hjet : HasFDerivAt (physicalDispersionJetPlus P) J 0 := by
    have hfun : physicalDispersionJetPlus P =
        fun q => (P.s0.1 : ℂ) * P.y.1 + J q := by
      funext q
      simp [physicalDispersionJetPlusLinearCLM_apply, J,
        physicalDispersionJetPlus, Complex.ofRealCLM_apply]
      ring
    have hJ0 : HasFDerivAt (fun q : ℝ × ℝ => J q) J (0 : ℝ × ℝ) :=
      J.hasFDerivAt
    have h := hJ0.const_add ((P.s0.1 : ℂ) * P.y.1)
    simpa only [hfun] using h
  have hgrad (q : ℝ × ℝ) :
      (fderiv ℝ P.D.μ p) (T q) =
        (bareGradientCoordinates P.D p).1 * (q.1 : ℂ) +
          (bareGradientCoordinates P.D p).2 * (q.2 : ℂ) := by
    have hcoord : T q = (q.1 : ℂ) + (q.2 : ℂ) * Complex.I := by
      simp [T, physicalPlaneToComplex, Complex.equivRealProdCLM_symm_apply]
    have hq1 : (q.1 : ℂ) = (q.1 : ℝ) • (1 : ℂ) := by simp
    have hq2 : (q.2 : ℂ) * Complex.I = (q.2 : ℝ) • Complex.I := by
      simp [smul_eq_mul]
    rw [hcoord, map_add]
    have hfirst : (fderiv ℝ P.D.μ p) (q.1 : ℂ) =
        (q.1 : ℝ) • (fderiv ℝ P.D.μ p) 1 := by
      rw [hq1, map_smul]
    have hsecond : (fderiv ℝ P.D.μ p) ((q.2 : ℂ) * Complex.I) =
        (q.2 : ℝ) • (fderiv ℝ P.D.μ p) Complex.I := by
      rw [hq2, map_smul]
    rw [hfirst, hsecond]
    simp only [bareGradientCoordinates, RCLike.real_smul_eq_coe_mul]
    calc
      (q.1 : ℂ) * (fderiv ℝ P.D.μ p) 1 +
          (q.2 : ℂ) * (fderiv ℝ P.D.μ p) Complex.I =
        (fderiv ℝ P.D.μ p) 1 * (q.1 : ℂ) +
          (fderiv ℝ P.D.μ p) Complex.I * (q.2 : ℂ) := by
            rw [mul_comm (q.1 : ℂ) ((fderiv ℝ P.D.μ p) 1),
              mul_comm (q.2 : ℂ) ((fderiv ℝ P.D.μ p) Complex.I)]
      _ = _ := rfl
  have hlinear : ((fderiv ℝ P.D.μ p).comp T) - J =
      physicalDispersionLinearPlusCLM P := by
    apply ContinuousLinearMap.ext
    intro q
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      physicalDispersionJetPlusLinearCLM_apply,
      physicalDispersionLinearPlusCLM_apply, hgrad]
    simp [p, physicalDispersionLinearPlus, physicalDispersionLinearCoefficient,
      physicalChartLinearCoefficient, physicalDispersionPlusPoint,
      bareGradientCoordinates]
    ring_nf
  have hH : HasFDerivAt H (physicalDispersionLinearPlusCLM P) 0 := by
    convert hmu.sub hjet using 1
    · exact hlinear.symm
  have hr : 0 < min 1 (F.s₀.1 /
      (4 * (dressedSourceChartControl F.source).matrixBound)) := by
    exact lt_min (by norm_num) (div_pos F.s₀.property
      (mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos))
  have hlocal : (fun k : ℝ × ℝ => physicalDressedDispersion P k) =ᶠ[nhds c]
      fun k => H (k - c) := by
    have hrhalf : 0 < min 1 (F.s₀.1 /
        (4 * (dressedSourceChartControl F.source).matrixBound)) / 2 := by positivity
    filter_upwards [Metric.ball_mem_nhds c hrhalf] with k hk
    let q := k - c
    have hq : momentumNorm q < min 1
        (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) := by
      have hnorm : ‖q‖ < min 1
          (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) / 2 := by
        simpa [q, Metric.mem_ball, dist_eq_norm] using hk
      calc
        momentumNorm q ≤ 2 * ‖q‖ := momentumNorm_le_two_productNorm_shell q
        _ < min 1 (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) := by
          nlinarith
    have hk' : c + q = k := by simp [q]
    simpa [H, P, c, q, hk'] using F.plus_localFormula y q hq
  have hshift : HasFDerivAt (fun k : ℝ × ℝ => k - c)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) c := by
    simpa using (hasFDerivAt_id c).sub_const c
  have hHpoint : HasFDerivAt H (physicalDispersionLinearPlusCLM P) (c - c) := by
    simpa using hH
  have htranslated := (HasFDerivAt.comp (f := fun k : ℝ × ℝ => k - c)
    c hHpoint hshift)
  have htranslated' : HasFDerivAt (fun k : ℝ × ℝ => H (k - c))
      (physicalDispersionLinearPlusCLM P) c := by
    simpa [Function.comp_def] using htranslated
  have hresult := htranslated'.congr_of_eventuallyEq hlocal
  simpa [P, c] using hresult

end TiltedIsing.Impl.RG
