-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceShellData
public import TiltedIsing.Impl.RG.DressedDispersionSourceGlobalGevrey
public import TiltedIsing.Impl.RG.DressedDispersionSourceUniformGeometry
public import TiltedIsing.Impl.RG.DressedDispersionShellFamily

import Mathlib.Tactic

/-!
# Source-derived infrared shell family

For every source parameter, the physical dressed dispersion is a shell datum.  The common local
lower bounds and zero separation are derived from the source chart, so one common infrared scale
works throughout the parameter ball (§5.4.1 [`sec:infrared-scales`]; §5.4.3 [`sec:physical-matching`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- The shell datum for the physical dressed dispersion at a source parameter. -/
noncomputable def DressedDispersionSourceFamilySmall.physicalShellDispersion
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) : ShellDispersionData := by
  let P := dressedDispersionSourceFamilySetup F.toSourceFamily y
  refine
    { D := physicalDressedDispersion P
      p := fun flavor =>
        (Complex.re (physicalDispersionPoint P flavor),
          Complex.im (physicalDispersionPoint P flavor))
      differential := fun flavor =>
        if flavor = 0 then physicalDispersionLinearPlusCLM P
        else physicalDispersionLinearMinusCLM P
      D_periodic := physicalDressedDispersion_periodic P
      D_gevreyTwo := ?_
      p_ne := ?_
      zero := ?_
      hasDifferential := ?_
      differential_bijective := ?_ }
  · exact F.physicalDressedDispersion_isGevreyTwo y
  · have hy : F.sourceParameter y = y := Subtype.ext rfl
    have h := F.physicalCenters_ne (F.sourceParameter y)
    simpa [P, hy, physicalDispersionPoint, physicalDispersionPlusCenter,
      physicalDispersionMinusCenter] using h
  · intro flavor
    fin_cases flavor
    · exact dressedDispersionSourceFamily_plusZero F.toSourceFamily y
    · exact dressedDispersionSourceFamily_minusZero F.toSourceFamily y
  · intro flavor
    fin_cases flavor
    · exact F.plus_hasFDerivAt y
    · have hplus := F.plus_hasFDerivAt y
      have hsym : ∀ k,
          physicalDressedDispersion P (-k) = star (physicalDressedDispersion P k) :=
        dressedDispersionSourceFamily_dressedConjugation F.toSourceFamily y
      have hminus := hasFDerivAt_reflectedConjugate
        (physicalDressedDispersion P)
        (physicalDispersionPlusCenter P)
        (physicalDispersionLinearPlusCLM P) hplus hsym
      simpa [P, physicalDispersionPoint, physicalDispersionPlusPoint,
        physicalDispersionPlusCenter, physicalDispersionMinusCenter,
        physicalDispersionLinearMinusCLM, Complex.equivRealProd] using hminus
  · intro flavor
    fin_cases flavor
    · have hplus : Function.Bijective (physicalDispersionLinearPlusCLM P) := by
        have h := F.toSourceFamily.plusLinear_bijective y
        constructor
        · intro q r hqr
          apply h.1
          rw [physicalDispersionLinearPlusCLM_apply P q,
            physicalDispersionLinearPlusCLM_apply P r] at hqr
          exact hqr
        · intro z
          rcases h.2 z with ⟨q, hq⟩
          exact ⟨q, (physicalDispersionLinearPlusCLM_apply P q).trans hq⟩
      simpa using hplus
    · have hplus : Function.Bijective (physicalDispersionLinearPlusCLM P) := by
        have h := F.toSourceFamily.plusLinear_bijective y
        constructor
        · intro q r hqr
          apply h.1
          rw [physicalDispersionLinearPlusCLM_apply P q,
            physicalDispersionLinearPlusCLM_apply P r] at hqr
          exact hqr
        · intro z
          rcases h.2 z with ⟨q, hq⟩
          exact ⟨q, (physicalDispersionLinearPlusCLM_apply P q).trans hq⟩
      have hneg : Function.Bijective sourceNegId := by
        constructor
        · intro q r hqr
          have h := congrArg (fun z : ℝ × ℝ => -z) hqr
          simpa [sourceNegId] using h
        · intro q
          exact ⟨-q, by simp [sourceNegId]⟩
      have hconj : Function.Bijective
          (Complex.conjLIE.toContinuousLinearMap : ℂ → ℂ) := by
        constructor
        · intro z w hzw
          have h := congrArg star hzw
          simpa using h
        · intro z
          exact ⟨star z, by simp⟩
      have hcomp := hconj.comp (hplus.comp hneg)
      have hfun : (physicalDispersionLinearMinusCLM P) =
          fun q => star (physicalDispersionLinearPlusCLM P (-q)) := by
        funext q
        simp [physicalDispersionLinearMinusCLM, sourceNegId,
          Complex.conjLIE_apply]
      simp only [if_neg (by decide : (1 : Fin 2) ≠ 0)]
      change Function.Bijective (physicalDispersionLinearMinusCLM P)
      rw [hfun]
      exact hcomp

/-- The source family has a single infrared-shell scale and common pointwise local bounds.
All fields are derived from the bare family and the dressed chart bounds. -/
theorem DressedDispersionSourceFamilySmall.uniformShellFamilyData_exists
    (F : DressedDispersionSourceFamilySmall) :
    ∃ G : UniformInfraredShellFamilyData
      (DressedSourceParameter F.s₀.1 F.bStar),
      G.localRadius ≤
        min 1 (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) := by
  obtain ⟨r, c, hr, hc, hlocal⟩ := F.uniformBothZeroLowerBounds
  obtain ⟨δ, hδ, hsep⟩ := F.uniformZeroSeparation
  let rho := min 1 (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound))
  let r' := min r (rho / 2)
  have hrho : 0 < rho := by
    dsimp [rho]
    exact lt_min (by norm_num) (div_pos F.s₀.property
      (mul_pos (by norm_num) (dressedSourceChartControl F.source).matrixBound_pos))
  have hr' : 0 < r' := by dsimp [r']; exact lt_min hr (by positivity)
  refine ⟨{
    dispersion := F.physicalShellDispersion
    localRadius := r'
    localConstant := c
    localRadius_pos := hr'
    localConstant_pos := hc
    localLowerBound := ?_
    zeroSeparation := δ
    zeroSeparation_pos := hδ
    zeroSeparation_le := ?_
    chi := F.source.chart.chi
    chi_gevreyTwo := F.source.cutoffGevreyTwo
    chi_even := F.source.cutoffEven
    chi_radial := F.source.chart.chi_radial
    chi_antitone := F.source.cutoffAntitone
    chi_one := F.source.chart.chi_one
    chi_zero := F.source.chart.chi_zero }, ?_⟩
  · intro y flavor q hq
    have hqR : q ∈ Metric.ball (0 : ℝ × ℝ) r :=
      (Metric.ball_subset_ball (min_le_left r (rho / 2))) hq
    obtain ⟨⟨hDp, hLp⟩, ⟨hDm, hLm⟩⟩ := hlocal y q hqR
    fin_cases flavor
    · exact ⟨by simpa [DressedDispersionSourceFamilySmall.physicalShellDispersion,
          physicalDispersionPoint, physicalDispersionPlusCenter] using hDp,
        by simpa [DressedDispersionSourceFamilySmall.physicalShellDispersion,
          physicalDispersionPoint, physicalDispersionLinearPlusCLM_apply] using hLp⟩
    · exact ⟨by simpa [DressedDispersionSourceFamilySmall.physicalShellDispersion,
          physicalDispersionPoint, physicalDispersionMinusCenter] using hDm,
        by simpa [DressedDispersionSourceFamilySmall.physicalShellDispersion,
          physicalDispersionPoint, physicalDispersionLinearMinusCLM_apply] using hLm⟩
  · intro y
    simpa [DressedDispersionSourceFamilySmall.physicalShellDispersion,
      physicalDispersionPoint, physicalDispersionPlusPoint,
      physicalDispersionPlusCenter, physicalDispersionMinusCenter,
      dressedDispersionSourceFamilySetup, dressedSourceSetupAt,
      DressedDispersionSourceFamilySmall.toSourceFamily,
      dressedDispersionFamilyChartPoint, Complex.equivRealProd] using hsep y
  · dsimp [r', rho]
    exact min_le_right _ _ |>.trans (by linarith [hrho])

/-- A source-generated uniform shell family; its `dStar` is independent of the moving
parameter. -/
noncomputable def DressedDispersionSourceFamilySmall.uniformShellFamilyData
    (F : DressedDispersionSourceFamilySmall) :
    UniformInfraredShellFamilyData (DressedSourceParameter F.s₀.1 F.bStar) :=
  Classical.choose (F.uniformShellFamilyData_exists)

theorem DressedDispersionSourceFamilySmall.uniformShellFamilyData_localRadius_le_chartRadius
    (F : DressedDispersionSourceFamilySmall) :
    F.uniformShellFamilyData.localRadius ≤
      min 1 (F.s₀.1 / (4 * (dressedSourceChartControl F.source).matrixBound)) :=
  Classical.choose_spec F.uniformShellFamilyData_exists

/-- The shell record at every source parameter is made with the same canonical scale. -/
noncomputable def DressedDispersionSourceFamilySmall.physicalShellData
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) : InfraredShellData :=
  uniformInfraredShellFamilyData.shell F.uniformShellFamilyData y

theorem DressedDispersionSourceFamilySmall.physicalShellData_dStar
    (F : DressedDispersionSourceFamilySmall)
    (y : DressedSourceParameter F.s₀.1 F.bStar) :
    (F.physicalShellData y).dStar =
      uniformInfraredShellScale F.uniformShellFamilyData := rfl

end TiltedIsing.Impl.RG

