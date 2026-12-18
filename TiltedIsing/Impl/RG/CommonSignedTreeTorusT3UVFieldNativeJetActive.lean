-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetDiagonal
import Mathlib.Data.Matrix.Mul

/-! # The active native compensator on the quotient jet section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped Classical Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Restrict both outgoing waves to the outer cutoff. Their pullback of
the onsite jet is the actual compensating diagonal used before the UV
contraction. The inactive columns vanish on both colours. -/
theorem uvFieldNativeSection_compensator_activeGridDiagonal
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup frame.family frame.member))
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) :
    let P := sourceFastSetup frame.family frame.member
    let τ := G.flavorTwist O
    let q := finiteVolumeBBFGridMomentum Γ[T] τ ∘ G.grid
    let I := coefficientRgRetainedCutoffModes O 0 q
    let M := Matrix.diagonal (fun i : Fin G.modes => if i ∈ I then (1 : ℂ) else 0)
    let B : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridBlack Γ[T] τ (infraredLabelFlavor (ix l).1.1, (ix l).1.2, (ix l).2)
        (G.grid i)
    let W : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridWhite Γ[T] τ (infraredLabelFlavor (ix l).1.1, (ix l).1.2, (ix l).2)
        (G.grid i)
    (B * M).transpose * uvFieldNativeSectionCompensator P ix * (W * M) =
      Matrix.diagonal fun i =>
        if i ∈ I then witnessMovingCompensatingJet P
          (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) else 0 := by
  intro P τ q I M B W
  have hDiagonal := uvFieldNativeSection_compensator_gridDiagonal G O ix P
  let a (i : Fin G.modes) := if (G.grid i).1 = 0 then physicalDispersionJetPlus P (q i)
    else physicalDispersionJetMinus P (q i)
  change B.transpose * uvFieldNativeSectionCompensator P ix * W = Matrix.diagonal a at hDiagonal
  rw [Matrix.transpose_mul, show M.transpose = M from Matrix.diagonal_transpose _]
  calc
    _ = M * (B.transpose * uvFieldNativeSectionCompensator P ix * W) * M := by
      simp only [Matrix.mul_assoc]
    _ = _ := ?_
  rw [hDiagonal]
  simp only [M, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : i ∈ I
  · have hActive : 0 < adaptedInfraredCutoff O 0 (q i) :=
      lt_of_le_of_ne (infraredCutoff_value_bounds O.shell _).1 (Finset.mem_filter.mp hi).2.symm
    have hJet := frame.compensatingJet_eq_activeFlavourJet_of_chart O (congrFun hp) (congrFun hχ)
      (G.grid i) hActive
    change witnessMovingCompensatingJet P
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹) = a i at hJet
    simp only [hi, ite_true, one_mul, mul_one, hJet]
  · simp [hi]

end TiltedIsing.Impl.RG.Packet3
