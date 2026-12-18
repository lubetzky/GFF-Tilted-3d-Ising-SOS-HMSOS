-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialCenteredMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinear
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredCarry
import Mathlib.Tactic.Ring

/-! # The initial interaction defect in the running one-source chart -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- In the marked edge's coordinates, evaluating the running source
derivative at scale zero recovers the derivative of the actual first-step
source field (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgInitialOneSource_eq_centeredFirstStep
    [LinearOrder FieldOccurrence] {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (e : CoefficientRgEdge) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
    sourceRGRawOneSource (F := {e}) (sourceRGSourceFieldDifference D O.normalizedShells
      O.prescribedHistory O.initialInteraction (coefficientRgFirstStepSourceField w D.shell.p) 0)
      (fun _ => 1) n α (fun j => x j + u) =
        deriv (fun t => coefficientRgFirstStepCenteredSourceField w D.shell.p e t n α x) 0 := by
  intro u
  have hdir (t : ℂ) : t • (show CoefficientRgFiniteSource {e} from fun _ => 1) = fun _ => t := by
    funext i
    simp
  simp only [sourceRGRawOneSource, sourceRGSourceFieldDifference, hdir,
    coefficientRgFirstStepCenteredSourceField, u]

/-- If the matched flow uses an exponential rate no faster than the one
already established for an endpoint, its recorded decay parameter pays that
endpoint estimate (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.endpointRate_le_mul_dBeta_of_rate
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    {rate M : ℝ} (hβ : 0 ≤ O.beta) (hrate : O.movingExponent ≤ rate) (hM : 0 ≤ M) :
    M * Real.exp (-rate * Real.rpow O.beta (2 / 5 : ℝ)) ≤
      (M / O.movingConstant) * O.dBeta := by
  rw [O.dBeta_eq]
  calc
    _ ≤ M * Real.exp (-O.movingExponent * Real.rpow O.beta (2 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrate)
          (Real.rpow_nonneg hβ _))) hM
    _ = _ := by
      rw [← mul_assoc, div_mul_cancel₀ _ O.movingConstant_pos.ne']

/-- The estimated first-step difference is the initial state minus the bare
state in the running weighted chart. The bare state is specified by its
coordinates, and the exact running derivative specifies the constructed state
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem coefficientRgInitialFlowState_of_endpointDefect
    [LinearOrder FieldOccurrence] {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (e : CoefficientRgEdge) (bare : Finset FieldOccurrence → ℂ)
    (κ ρ : ℝ) {free defect : SourceRGRawSourceSpace} {rate M : ℝ}
    (hβ : 0 ≤ O.beta) (hrate : O.movingExponent ≤ rate) (hM : 0 ≤ M) :
    let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
    let s := infraredScale D.shell 0
    let weight (i : SourceRGRawSourceIndex) :=
      (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ)
    let freeValue (i : SourceRGRawSourceIndex) :=
      coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel bare D.shell.p) (2 * i.1 + 2) i.2.1
        (fun j => i.2.2 j + u)
    (∀ i, free i = weight i * freeValue i) →
    (∀ i, defect i = weight i *
      (deriv (fun t => coefficientRgFirstStepCenteredSourceField w D.shell.p e t
        (2 * i.1 + 2) i.2.1 i.2.2) 0 - freeValue i)) →
    ‖defect‖ ≤ M * Real.exp (-rate * Real.rpow O.beta (2 / 5 : ℝ)) →
    ∃ state : SourceRGRawSourceSpace,
      (∀ i, state i = weight i *
        sourceRGRawOneSource (F := {e}) (sourceRGSourceFieldDifference D O.normalizedShells
          O.prescribedHistory O.initialInteraction (coefficientRgFirstStepSourceField w D.shell.p) 0)
          (fun _ => 1) (2 * i.1 + 2) i.2.1 (fun j => i.2.2 j + u)) ∧
      state - free = defect ∧ ‖state - free‖ ≤ (M / O.movingConstant) * O.dBeta := by
  intro u s weight freeValue hfree hdefect hnorm
  refine ⟨defect + free, ?_, add_sub_cancel_right defect free, ?_⟩
  · intro i
    rw [lp.coeFn_add, Pi.add_apply, hdefect i, hfree i,
      coefficientRgInitialOneSource_eq_centeredFirstStep]
    ring
  · rw [add_sub_cancel_right]
    exact hnorm.trans (O.endpointRate_le_mul_dBeta_of_rate hβ hrate hM)

end TiltedIsing.Impl.RG
