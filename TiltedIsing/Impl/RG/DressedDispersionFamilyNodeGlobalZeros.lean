-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFamilyNodeExactZeros
public import TiltedIsing.Impl.RG.DressedDispersionFamilyFastPlateau
public import TiltedIsing.Impl.RG.DressedDispersionShellDerivation

import Mathlib.Tactic

/-! # Global torus zero set of the moving dressed dispersion

The compactly supported chart corrections remove the bare zeros and replace them by exactly
the two moving centers (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/

@[expose] public section

namespace TiltedIsing.Impl.RG

private theorem dressedExactZero_smallScale_le_epsilon
    (F : DressedDispersionSourceExactZeroFamily) :
    F.s₀.1 ≤ dressedSourceContinuityEpsilon F.source := by
  have hsmall := dressedDispersionSourceSmallScale_spec F.source
  have hε := dressedSourceContinuityEpsilon_spec F.source
  have hfast : dressedSourceFastScale F.source ≤
      dressedDispersionSourceSmallScale F.source :=
    (dressedSourceFastScale_spec F.source).2.1
  calc
    F.s₀.1 ≤ dressedDispersionFamilyExactZeroScale F.source := F.s₀_small
    _ ≤ dressedDispersionFamilyNodeScale F.source :=
      dressedDispersionFamilyExactZeroScale_le_nodeScale F.source
    _ ≤ dressedSourceFastScale F.source :=
      dressedDispersionFamilyNodeScale_le_fastScale F.source
    _ ≤ dressedDispersionSourceSmallScale F.source := hfast
    _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1

private theorem dressedExactZero_chartScale_lt_pi
    (F : DressedDispersionSourceExactZeroFamily) :
    (dressedSourceChartControl F.source).matrixBound * F.s₀.1 < Real.pi := by
  let M := (dressedSourceChartControl F.source).matrixBound
  have hM : 0 < M := (dressedSourceChartControl F.source).matrixBound_pos
  have heps := dressedExactZero_smallScale_le_epsilon F
  have hsource := dressedSourceContinuityEpsilon_support_scale F.source
  have hfrac : M / (M + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  calc
    M * F.s₀.1 ≤ M * (Real.pi / (M + 1)) := by
      apply mul_le_mul_of_nonneg_left _ hM.le
      exact heps.trans hsource
    _ = Real.pi * (M / (M + 1)) := by ring
    _ < Real.pi * 1 := mul_lt_mul_of_pos_left hfrac Real.pi_pos
    _ = Real.pi := by ring

private theorem dressedExactZero_supported_chart_lt_pi
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ)
    (hcut : physicalDispersionAdaptedCutoff (F.physicalSetup y) q ≠ 0) :
    momentumNorm q < Real.pi := by
  let S := F.toSmall
  let C := dressedSourceChartControl F.source
  have hcutChart : dressedDispersionFamilyAdaptedCutoff F.source.chart S.s₀ y.1 q ≠ 0 := by
    have hcutEq := dressedDispersionSourceFamilySetup_cutoff_eq S.toSourceFamily y q
    have hcutPhysical : physicalDispersionAdaptedCutoff
        (dressedDispersionSourceFamilySetup S.toSourceFamily y) q ≠ 0 := by
      change physicalDispersionAdaptedCutoff (F.physicalSetup y) q ≠ 0
      exact hcut
    rw [hcutEq] at hcutPhysical
    change dressedDispersionFamilyAdaptedCutoff F.source.chart S.s₀ y.1 q ≠ 0
    exact hcutPhysical
  have hs0Chart : S.s₀.1 ≤ C.scaleBound := by
    have hsmall := dressedDispersionSourceSmallScale_spec F.source
    have heps := dressedSourceContinuityEpsilon_spec F.source
    have h1 := dressedDispersionFamilyExactZeroScale_le_nodeScale F.source
    calc
      S.s₀.1 ≤ dressedDispersionFamilyExactZeroScale F.source := F.s₀_small
      _ ≤ dressedDispersionFamilyNodeScale F.source := h1
      _ ≤ dressedSourceFastScale F.source := dressedDispersionFamilyNodeScale_le_fastScale F.source
      _ ≤ dressedDispersionSourceSmallScale F.source := (dressedSourceFastScale_spec F.source).2.1
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := heps.2.1
      _ = C.scaleBound := rfl
  have hbChart : F.bStar ≤ C.scaleBound := by
    have hsmall := dressedDispersionSourceSmallScale_spec F.source
    have heps := dressedSourceContinuityEpsilon_spec F.source
    calc
      F.bStar ≤ dressedDispersionFamilyExactZeroScale F.source := F.bStar_small
      _ ≤ dressedDispersionFamilyNodeScale F.source :=
        dressedDispersionFamilyExactZeroScale_le_nodeScale F.source
      _ ≤ dressedSourceFastScale F.source := dressedDispersionFamilyNodeScale_le_fastScale F.source
      _ ≤ dressedDispersionSourceSmallScale F.source := (dressedSourceFastScale_spec F.source).2.1
      _ ≤ dressedSourceContinuityEpsilon F.source := hsmall.2.1
      _ ≤ dressedSourceChartEpsilon F.source := heps.2.1
      _ = C.scaleBound := rfl
  have hsupport := C.plusSupport S.s₀.1 S.s₀.property hs0Chart
    F.bStar F.bStar_pos hbChart y.1 y.2 q hcutChart
  have hbound : momentumNorm q ≤ C.matrixBound * S.s₀.1 := hsupport
  have hstrict : C.matrixBound * S.s₀.1 < Real.pi := by
    change C.matrixBound * F.s₀.1 < Real.pi
    exact dressedExactZero_chartScale_lt_pi F
  exact hbound.trans_lt hstrict

/-- The full zero set on the momentum torus consists of the two moving centers, represented on
the universal cover together with their integer `2π` translates (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem DressedDispersionSourceExactZeroFamily.zeroSet_on_torus
    (F : DressedDispersionSourceExactZeroFamily)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (k : ℝ × ℝ) :
    physicalDressedDispersion (F.physicalSetup y) k = 0 ↔
      (∃ m n : ℤ, k = physicalDispersionPlusCenter (F.physicalSetup y) +
        (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) ∨
      (∃ m n : ℤ, k = physicalDispersionMinusCenter (F.physicalSetup y) +
        (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) := by
  let P := F.physicalSetup y
  let cp := physicalDispersionPlusCenter P
  let cm := physicalDispersionMinusCenter P
  let qp := physicalTorusChartDifference k cp
  let qm := physicalTorusChartDifference k cm
  constructor
  · intro hzero
    obtain ⟨mp, np, hrecp⟩ := physicalTorusChartDifference_reconstruct_shell k cp
    obtain ⟨mm, nm, hrecm⟩ := physicalTorusChartDifference_reconstruct_shell k cm
    by_cases hp : physicalDispersionAdaptedCutoff P qp ≠ 0
    · have hqpi := dressedExactZero_supported_chart_lt_pi F y qp (by simpa [P, qp] using hp)
      have hlocal : physicalDressedDispersion P (cp + qp) = 0 := by
        have h := hzero
        rw [hrecp, physicalDressedDispersion_periodic] at h
        simpa [P, cp, qp] using h
      have hqzero := F.plus_supported_zero_only y qp hqpi
        (by simpa [P, qp] using hp) (by simpa [P, cp, qp] using hlocal)
      left
      refine ⟨mp, np, ?_⟩
      calc
        k = cp + qp + (2 * Real.pi * (mp : ℝ), 2 * Real.pi * (np : ℝ)) := hrecp
        _ = physicalDispersionPlusCenter P +
            (2 * Real.pi * (mp : ℝ), 2 * Real.pi * (np : ℝ)) := by
          simp [cp, qp, hqzero]
    · by_cases hm : physicalDispersionAdaptedCutoff P qm ≠ 0
      · have hqmi := dressedExactZero_supported_chart_lt_pi F y qm (by simpa [P, qm] using hm)
        have hlocal : physicalDressedDispersion P (cm + qm) = 0 := by
          have h := hzero
          rw [hrecm, physicalDressedDispersion_periodic] at h
          simpa [P, cm, qm] using h
        have hqzero := F.minus_supported_zero_only y qm hqmi
          (by simpa [P, qm] using hm) (by simpa [P, cm, qm] using hlocal)
        right
        refine ⟨mm, nm, ?_⟩
        calc
          k = cm + qm + (2 * Real.pi * (mm : ℝ), 2 * Real.pi * (nm : ℝ)) := hrecm
          _ = physicalDispersionMinusCenter P +
              (2 * Real.pi * (mm : ℝ), 2 * Real.pi * (nm : ℝ)) := by
            simp [cm, qm, hqzero]
      · have hplusZero : physicalDispersionAdaptedCutoff P qp = 0 := by
          by_contra h
          exact hp h
        have hminusZero : physicalDispersionAdaptedCutoff P qm = 0 := by
          by_contra h
          exact hm h
        have hmu : P.mu k = 0 := by
          have hpointPlus : physicalTorusChartDifference k
              (Complex.re (physicalDispersionPoint P 0),
                Complex.im (physicalDispersionPoint P 0)) = qp := by rfl
          have hpointMinus : physicalTorusChartDifference k
              (Complex.re (physicalDispersionPoint P 1),
                Complex.im (physicalDispersionPoint P 1)) = qm := by rfl
          have hzero' := hzero
          unfold physicalDressedDispersion at hzero'
          rw [hpointPlus, hpointMinus] at hzero'
          change P.mu k - (physicalDispersionAdaptedCutoff P qp : ℂ) *
              physicalDispersionJetPlus P qp -
              (physicalDispersionAdaptedCutoff P qm : ℂ) *
                physicalDispersionJetMinus P qm = 0 at hzero'
          rw [hplusZero, hminusZero] at hzero'
          simpa using hzero'
        have hbare : F.source.chart.D.μ (physicalPlaneToComplex k) = 0 := by
          calc
            F.source.chart.D.μ (physicalPlaneToComplex k) = P.mu k := (P.mu_eq k).symm
            _ = 0 := hmu
        rcases (F.source.bareMomentumZeros k).mp hbare with hbarePlus | hbareMinus
        · obtain ⟨m, n, hk⟩ := hbarePlus
          have hplateau := F.toFast.bareZeros_in_cutoffPlateau y
          have hsetup : sourceFastSetup F.toFast y = P := by
            rfl
          have hcutBare : physicalDispersionCutoff P
              (Complex.equivRealProd (F.source.chart.p 0)) = 1 := by
            rw [← hsetup]
            exact hplateau.1
          have hcutK : physicalDispersionCutoff P k = 1 := by
            rw [hk]
            rw [physicalDispersionCutoff_periodic]
            exact hcutBare
          have hcutKzero : physicalDispersionCutoff P k = 0 := by
            change physicalDispersionAdaptedCutoff P qp +
              physicalDispersionAdaptedCutoff P qm = 0
            rw [hplusZero, hminusZero]
            norm_num
          rw [hcutK] at hcutKzero
          norm_num at hcutKzero
        · obtain ⟨m, n, hk⟩ := hbareMinus
          have hplateau := F.toFast.bareZeros_in_cutoffPlateau y
          have hsetup : sourceFastSetup F.toFast y = P := by
            rfl
          have hcutBare : physicalDispersionCutoff P
              (Complex.equivRealProd (F.source.chart.p 1)) = 1 := by
            rw [← hsetup]
            exact hplateau.2
          have hcutK : physicalDispersionCutoff P k = 1 := by
            rw [hk]
            rw [physicalDispersionCutoff_periodic]
            exact hcutBare
          have hcutKzero : physicalDispersionCutoff P k = 0 := by
            change physicalDispersionAdaptedCutoff P qp +
              physicalDispersionAdaptedCutoff P qm = 0
            rw [hplusZero, hminusZero]
            norm_num
          rw [hcutK] at hcutKzero
          norm_num at hcutKzero
  · rintro (⟨m, n, hk⟩ | ⟨m, n, hk⟩)
    · have hcenter := dressedDispersionSourceFamily_plusZero F.toSmall.toSourceFamily y
      rw [hk, physicalDressedDispersion_periodic]
      simpa [P, cp, DressedDispersionSourceExactZeroFamily.physicalSetup] using hcenter
    · have hcenter := dressedDispersionSourceFamily_minusZero F.toSmall.toSourceFamily y
      rw [hk, physicalDressedDispersion_periodic]
      simpa [P, cm, DressedDispersionSourceExactZeroFamily.physicalSetup] using hcenter

end TiltedIsing.Impl.RG
