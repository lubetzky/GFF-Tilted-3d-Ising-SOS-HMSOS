-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedCoefficient
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseBridge

/-! # Reading the mixed retained price in the outgoing staged seminorm -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

/-- A signed readback of the mixed coefficients on the low-mode mask
gives the corresponding outgoing presentation bound after field division. -/
theorem stagedMixedRetainedCoefficient_outgoing_le_atPrescribedRatios_of_read
    (w : Window) (ζ ζNext : ℂ) (j : ℕ) (H : ℝ) (hZ : ‖ζNext‖ ≤ 1 / 201)
    {r p : ℕ} (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (factor : ℂ) (u : PreparedCoords w)
    (hRead : ∀ S, stagedLowModeMask w S →
      u S = ∑' K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β),
        (stagedRetainedTerm tt K (stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o K factor)
          (stagedMixedRetainedCoefficient_finite_atPrescribedRatio w ζ j tt o K factor)).value S) :
    stagedNuExt w H (j + 1) (stagedLowModeProjection w (stagedFieldDivision w (1 + ζNext)⁻¹ u)) ≤
      ∑' K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β),
        ENNReal.ofReal ((H * Real.sqrt (201 / 400) * Real.sqrt (stagedScale j)) ^ K.degree *
          stagedScale j ^ ordinaryJetOrder (K.directions (fun i => (tt i).dirs))) *
          (stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o K factor).variation Set.univ := by
  classical
  let Kset := NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β)
  letI : Finite Kset := finite_retainedSubset _ _
  letI : Fintype Kset := Fintype.ofFinite _
  let t (K : Kset) := stagedRetainedTerm tt K (stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o K factor)
    (stagedMixedRetainedCoefficient_finite_atPrescribedRatio w ζ j tt o K factor)
  let l := (Finset.univ : Finset Kset).toList.map t
  have hProj : stagedLowModeProjection w u = stagedListValue l := by
    funext S
    rw [stagedLowModeProjection_apply]
    by_cases hS : stagedLowModeMask w S
    · rw [if_pos hS, hRead S hS, tsum_fintype]
      unfold stagedListValue l
      rw [List.map_map, Finset.sum_map_toList, Finset.sum_apply]
      rfl
    · rw [if_neg hS]
      have h := congrFun (stagedListValue_projection l) S
      rw [stagedLowModeProjection_apply, if_neg hS] at h
      exact h
  rw [stagedLowModeProjection_fieldDivision, hProj]
  refine (stagedNuExt_division_le_weight H j (ζNext) hZ l).trans_eq ?_
  change stagedWeightedListCost H j l = _
  rw [tsum_fintype]
  unfold stagedWeightedListCost l
  rw [List.map_map, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun K _ => ?_
  simp [t, stagedRetainedTerm]

/-- The readback and divided price at the selected pair of successive ratios. -/
theorem stagedMixedRetainedCoefficient_outgoing_le_of_read
    (w : Window) (g : ℝ) (j : ℕ) (H : ℝ) (hZ : ‖stagedStepZ w g j‖ ≤ 1 / 201)
    {r p : ℕ} (tt : Fin (r + 1) → StagedTerm w) (o : Fin p ↪ Fin (r + 1))
    (factor : ℂ) (u : PreparedCoords w)
    (hRead : ∀ S, stagedLowModeMask w S →
      u S = ∑' K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β),
        (stagedRetainedTerm tt K (stagedMixedRetainedCoefficient w g j tt o K factor)
          (stagedMixedRetainedCoefficient_finite w g j tt o K factor)).value S) :
    stagedNuExt w H (j + 1) (stagedLowModeProjection w (stagedStepDivision w g j u)) ≤
      ∑' K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β),
        ENNReal.ofReal ((H * Real.sqrt (201 / 400) * Real.sqrt (stagedScale j)) ^ K.degree *
          stagedScale j ^ ordinaryJetOrder (K.directions (fun i => (tt i).dirs))) *
          (stagedMixedRetainedCoefficient w g j tt o K factor).variation Set.univ :=
  stagedMixedRetainedCoefficient_outgoing_le_atPrescribedRatios_of_read w (zAt w g j) (stagedStepZ w g j) j H hZ tt o factor u hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
