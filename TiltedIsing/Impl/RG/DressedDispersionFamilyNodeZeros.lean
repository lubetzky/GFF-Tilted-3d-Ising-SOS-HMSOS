-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFamilyNodeScale
public import TiltedIsing.Impl.RG.DressedDispersionSourceTaylorBounds
public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastPlateau
public import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedShells

import Mathlib.Tactic

/-! # Global zero control for the dressed family

The local formula on the support of either adapted cutoff and the quadratic bare remainder
control zeros throughout the transition region (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG

private theorem dressedDispersionFamilyMinusAdaptedCutoff_eq_plus_node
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

private theorem dressedDispersionFamilyFixedTorusChart_addPeriod_iff_node
    (B : DressedDispersionFamilyChartData) (flavor : Fin 2) (ρ : ℝ)
    (k : ℝ × ℝ) (m n : ℤ) :
    k + dressedDispersionFamilyPeriod m n ∈
        dressedDispersionFamilyFixedTorusChart B flavor ρ ↔
      k ∈ dressedDispersionFamilyFixedTorusChart B flavor ρ := by
  constructor
  · rintro ⟨a, b, h⟩
    refine ⟨a - m, b - n, ?_⟩
    change momentumNorm (k + dressedDispersionFamilyPeriod m n -
      Complex.equivRealProd (B.p flavor) - dressedDispersionFamilyPeriod a b) < ρ at h
    change momentumNorm (k - Complex.equivRealProd (B.p flavor) -
      dressedDispersionFamilyPeriod (a - m) (b - n)) < ρ
    have heq : k - Complex.equivRealProd (B.p flavor) -
        dressedDispersionFamilyPeriod (a - m) (b - n) =
      k + dressedDispersionFamilyPeriod m n - Complex.equivRealProd (B.p flavor) -
        dressedDispersionFamilyPeriod a b := by
      ext <;> simp [dressedDispersionFamilyPeriod, Int.cast_sub] <;> ring
    rw [heq]
    exact h
  · rintro ⟨a, b, h⟩
    refine ⟨a + m, b + n, ?_⟩
    change momentumNorm (k + dressedDispersionFamilyPeriod m n -
      Complex.equivRealProd (B.p flavor) - dressedDispersionFamilyPeriod (a + m) (b + n)) < ρ
    change momentumNorm (k - Complex.equivRealProd (B.p flavor) -
      dressedDispersionFamilyPeriod a b) < ρ at h
    have heq : k + dressedDispersionFamilyPeriod m n -
        Complex.equivRealProd (B.p flavor) - dressedDispersionFamilyPeriod (a + m) (b + n) =
      k - Complex.equivRealProd (B.p flavor) - dressedDispersionFamilyPeriod a b := by
      ext <;> simp [dressedDispersionFamilyPeriod, Int.cast_add] <;> ring
    rw [heq]
    exact h

/-- A smaller source scale that absorbs the bare quadratic Taylor error and the compensating
transition jet into the uniformly invertible linear term (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
noncomputable def dressedDispersionFamilyExactZeroScale
    (B : DressedSourceWitnessedData) : ℝ :=
  let M := (dressedSourceChartControl B).matrixBound
  let c := (4 * M)⁻¹
  min (dressedDispersionFamilyNodeScale B)
    (min (c / (4 * dressedSourceBareCurvatureAmplitudeBound B * M))
      (Real.sqrt (c / (4 * (4 * M + 2)))))

theorem dressedDispersionFamilyExactZeroScale_pos (B : DressedSourceWitnessedData) :
    0 < dressedDispersionFamilyExactZeroScale B := by
  let M := (dressedSourceChartControl B).matrixBound
  let c := (4 * M)⁻¹
  have hM : 0 < M := (dressedSourceChartControl B).matrixBound_pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hamb := dressedSourceBareCurvatureAmplitudeBound_pos B
  have hT : 0 < c / (4 * dressedSourceBareCurvatureAmplitudeBound B * M) := by
    positivity
  have hJ : 0 < Real.sqrt (c / (4 * (4 * M + 2))) := by
    apply Real.sqrt_pos.2
    positivity
  dsimp [dressedDispersionFamilyExactZeroScale]
  exact lt_min (dressedDispersionFamilyNodeScale_pos B) (lt_min hT hJ)

theorem dressedDispersionFamilyExactZeroScale_le_nodeScale
    (B : DressedSourceWitnessedData) :
    dressedDispersionFamilyExactZeroScale B ≤ dressedDispersionFamilyNodeScale B :=
  min_le_left _ _

/-- The bare source family with the additional smallness needed for the global two-zero proof.
Every restriction is a source-selected scale bound, as quantified by “sufficiently small” in the
lemma (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
structure DressedDispersionSourceExactZeroFamily where
  source : DressedSourceWitnessedData
  s₀ : {x : ℝ // 0 < x}
  bStar : ℝ
  bStar_pos : 0 < bStar
  s₀_small : s₀.1 ≤ dressedDispersionFamilyExactZeroScale source
  bStar_small : bStar ≤ dressedDispersionFamilyExactZeroScale source

noncomputable def DressedDispersionSourceExactZeroFamily.toNodeFamily
    (F : DressedDispersionSourceExactZeroFamily) : DressedDispersionSourceNodeFamily :=
  { source := F.source
    s₀ := F.s₀
    bStar := F.bStar
    bStar_pos := F.bStar_pos
    s₀_small := F.s₀_small.trans (dressedDispersionFamilyExactZeroScale_le_nodeScale F.source)
    bStar_small := F.bStar_small.trans (dressedDispersionFamilyExactZeroScale_le_nodeScale F.source) }

noncomputable def DressedDispersionSourceExactZeroFamily.toFast
    (F : DressedDispersionSourceExactZeroFamily) : DressedDispersionSourceFastFamily :=
  F.toNodeFamily.toFast

noncomputable def DressedDispersionSourceExactZeroFamily.toSmall
    (F : DressedDispersionSourceExactZeroFamily) : DressedDispersionSourceFamilySmall :=
  F.toNodeFamily.toSmall

/-- On the support of the plus adapted cutoff, the source physical formula has only the plus
compensating term (eq. (5.21) [`eq:physical-dispersion`]). -/
theorem DressedDispersionSourceFamilySmall.plus_supportedFormula
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ)
    (hq : momentumNorm q < Real.pi)
    (hcut : physicalDispersionAdaptedCutoff
      (dressedDispersionSourceFamilySetup F.toSourceFamily y) q ≠ 0) :
    physicalDressedDispersion
        (dressedDispersionSourceFamilySetup F.toSourceFamily y)
        (physicalDispersionPlusCenter
          (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q) =
      (dressedDispersionSourceFamilySetup F.toSourceFamily y).mu
          (physicalDispersionPlusCenter
            (dressedDispersionSourceFamilySetup F.toSourceFamily y) + q) -
        (physicalDispersionAdaptedCutoff
          (dressedDispersionSourceFamilySetup F.toSourceFamily y) q : ℂ) *
          physicalDispersionJetPlus
            (dressedDispersionSourceFamilySetup F.toSourceFamily y) q := by
  let P := dressedDispersionSourceFamilySetup F.toSourceFamily y
  let C := dressedSourceChartControl F.source
  let centerPlus := physicalDispersionPlusCenter P
  let centerMinus := physicalDispersionMinusCenter P
  let k := centerPlus + q
  let qMinus := physicalTorusChartDifference k centerMinus
  have hq₁ : -Real.pi < q.1 ∧ q.1 < Real.pi := by
    have habs : |q.1| < Real.pi := by
      calc
        |q.1| ≤ max |q.1| |q.2| := le_max_left _ _
        _ ≤ momentumNorm q := momentumProductNorm_le q
        _ < Real.pi := hq
    exact abs_lt.mp habs
  have hq₂ : -Real.pi < q.2 ∧ q.2 < Real.pi := by
    have habs : |q.2| < Real.pi := by
      calc
        |q.2| ≤ max |q.1| |q.2| := le_max_right _ _
        _ ≤ momentumNorm q := momentumProductNorm_le q
        _ < Real.pi := hq
    exact abs_lt.mp habs
  have hplusTau : physicalTorusChartDifference k centerPlus = q := by
    exact physicalTorusChartDifference_add_interior_shell centerPlus q
      hq₁.1 hq₁.2 hq₂.1 hq₂.2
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
    exact hcut
  have hplusChart := C.plusSupportInFixedChart F.s₀.1 F.s₀.property hs₀Chart
    F.bStar F.bStar_pos hbChart y.1 y.2 q hplusNonzero
  have hkPlus : k ∈ dressedDispersionFamilyFixedTorusChart F.source.chart 0
      C.fixedChartRadius := by
    simpa [k, centerPlus, hcenters.1] using hplusChart
  have hminusCut : physicalDispersionAdaptedCutoff P qMinus = 0 := by
    by_contra hnonzero
    have hminusChartCut :
        dressedDispersionFamilyMinusAdaptedCutoff F.source.chart F.s₀ y.1 qMinus ≠ 0 := by
      rw [dressedDispersionFamilyMinusAdaptedCutoff_eq_plus_node]
      rw [← hsetupCut qMinus]
      exact hnonzero
    have hminusChart := C.minusSupportInFixedChart F.s₀.1 F.s₀.property hs₀Chart
      F.bStar F.bStar_pos hbChart y.1 y.2 qMinus hminusChartCut
    have hkMinusBase : centerMinus + qMinus ∈
        dressedDispersionFamilyFixedTorusChart F.source.chart 1 C.fixedChartRadius := by
      simpa [centerMinus, hcenters.2] using hminusChart
    obtain ⟨m, n, hrec⟩ := physicalTorusChartDifference_reconstruct_shell k centerMinus
    have hrec' : k = centerMinus + qMinus + dressedDispersionFamilyPeriod m n := by
      simpa [qMinus, dressedDispersionFamilyPeriod] using hrec
    have hkMinus : k ∈ dressedDispersionFamilyFixedTorusChart F.source.chart 1
        C.fixedChartRadius := by
      rw [hrec']
      exact (dressedDispersionFamilyFixedTorusChart_addPeriod_iff_node F.source.chart 1
        C.fixedChartRadius (centerMinus + qMinus) m n).2 hkMinusBase
    exact (Set.disjoint_left.mp C.fixedChartsDisjoint) hkPlus hkMinus
  change P.mu k -
      (physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k centerPlus) : ℂ) *
        physicalDispersionJetPlus P (physicalTorusChartDifference k centerPlus) -
      (physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k centerMinus) : ℂ) *
        physicalDispersionJetMinus P (physicalTorusChartDifference k centerMinus) =
      P.mu k - (physicalDispersionAdaptedCutoff P q : ℂ) *
        physicalDispersionJetPlus P q
  rw [hplusTau, hminusCut]
  simp [k, P]

end TiltedIsing.Impl.RG
