-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialOuterMarkedLift
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
import Mathlib.Tactic

/-! # Marked exterior readout on the ambient labelled source set -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ENNReal

/-- The supported marked table realizes the labelled source readout on
any finite ambient edge set containing those labels. -/
theorem vacuumPlanarSpatial_markedReadout_eq_zeroJet
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ)
    {J : Finset CoefficientRgEdge} {n : ℕ} (e : Fin n → J)
    (k : ℕ) (α : Fin k → JetLeg) (x : Fin k → Pt) :
    coefficientRgSourceTaylorReadout
      (fun U : CoefficientRgFiniteSource J => coefficientRgFirstStepSourceField w p U k α x) e =
      coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
        (fun S => vacuumPlanarTaylorMultiplicity e * w S (coefficientRgSourceTupleMultiIndex e)) p)
        k α x := by
  classical
  by_cases h : 2 ≤ k ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · let occ := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
    let S := Finset.univ.image occ
    let phase := initialEndpoint_orderingSign occ * infraredFermiPhase p (fun i => (α i).1) x
    have hS : S.Nonempty :=
      ⟨occ ⟨0,by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    let v : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ := fun _ m => w S m
    have hs := coefficientRgFirstStepSourcePart_summable_of_markedNorm w a c ρ hw S hS J
    have hpos : (0 : ℝ) < ρ := by exact_mod_cast hρ
    obtain ⟨P,hP⟩ := coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
      v J hpos hs
    have hf : (fun U : CoefficientRgFiniteSource J => coefficientRgFirstStepSourceField w p U k α x) =
        fun U => phase • coefficientRgFirstStepUltravioletSource v J U := by
      funext U
      simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_left h]
      change initialEndpoint_orderedSupport (coefficientRgFirstStepSourcePart w U) occ *
        infraredFermiPhase p (fun i => (α i).1) x = phase * coefficientRgFirstStepSourcePart v U ∅
      have hPart : coefficientRgFirstStepSourcePart v U ∅ =
          coefficientRgFirstStepSourcePart w U S := rfl
      have hocc : @Finset.image (Fin k) FieldOccurrence LinearOrder.toDecidableEq occ Finset.univ = S := by
        ext y
        simp only [S, Finset.mem_image]
      rw [hPart, initialEndpoint_orderedSupport, hocc]
      exact mul_right_comm _ _ _
    have hread : coefficientRgSourceTaylorReadout
          (fun U => phase • coefficientRgFirstStepUltravioletSource v J U) e =
        phase * coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource v J) e := by
      unfold coefficientRgSourceTaylorReadout
      rw [iteratedFDeriv_const_smul_apply' hP.analyticAt.contDiffAt, smul_apply, smul_eq_mul]
      exact mul_left_comm _ _ _
    rw [hf, hread, vacuumPlanar_ultravioletReadout_eq_multiplicity v J hpos hs e]
    simp only [coefficientRgZeroJetRaw, ite_eq_left h, coefficientRgTorusFirstStepOrderedBulkKernel,
      initialEndpoint_orderedSupport, v, phase, occ]
    have hocc : @Finset.image (Fin k) FieldOccurrence LinearOrder.toDecidableEq occ Finset.univ = S := by
      ext y
      simp only [S, Finset.mem_image]
    change _ = initialEndpoint_orderingSign occ * (_ * w _ _) * _
    rw [hocc]
    ring
  · simp [coefficientRgSourceTaylorReadout, coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, h]

end TiltedIsing.Impl.RG.Packet3
