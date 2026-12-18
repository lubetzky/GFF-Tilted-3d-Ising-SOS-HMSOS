-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedLimit
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionDatumMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass

/-! # Native field allocation of the absolute corrected children -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- The expanded native envelope keeps the exact order and both
factorials of the source allocation. This form uses arbitrary raw
children, in particular the absolute cutoff-corrected coefficient. -/
theorem emittedNative_allocatedEnvelope_eq_counted
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (B : SourceWord → Raw)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r+1)) (word : SourceWord)
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    vacuumPlanarAllocatedCorrectionEnvelope g d B word d.external α x =
      ((r+1).factorial : ℝ)⁻¹ * ∑ owner : Fin word.length → Fin (r+1),
        sourceAllocationFactor owner *
          vacuumPlanarCorrectionDatumEnvelope d.family g.value
            (sourceRGRawMaskedInput d.family d.mask (fun i => B (subword word owner i))) α x := by
  unfold vacuumPlanarAllocatedCorrectionEnvelope
  rw [norm_inv, Complex.norm_natCast, Finset.mul_sum]
  apply congrArg (((r+1).factorial : ℝ)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro owner _
  let child := sourceRGRawMaskedInput d.family d.mask (fun i => B (subword word owner i))
  let E := vacuumPlanarCorrectionDatumEnvelope d.family g.value child α x
  have hC : vacuumPlanarCorrectionColorEnvelope g d (fun i => B (subword word owner i))
      d.external α x = (E : ℂ) := by
    let F (a : Fin d.external → JetLeg) (z : Fin d.external → Pt) : ℂ :=
      vacuumPlanarCorrectionDatumEnvelope d.family g.value child a z
    change sourceRGRawSector F d.external α x = F α x
    unfold sourceRGRawSector
    rw [dite_eq_left (rfl : d.external = d.external)]
  have hE : 0 ≤ E := tsum_nonneg (fun _ => norm_nonneg _)
  have hFactor := congrArg norm (sourceAllocationFactor_eq_subword word owner)
  rw [Complex.norm_real, Real.norm_of_nonneg (sourceAllocationFactor_le_one owner).1,
    norm_mul] at hFactor
  rw [hC, Complex.norm_real, Real.norm_of_nonneg hE, ← mul_assoc, ← hFactor]

end TiltedIsing.Impl.RG.Packet3

