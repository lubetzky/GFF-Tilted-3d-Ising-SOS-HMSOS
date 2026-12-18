-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyPositiveEvenReadbackProofs

/-! # Positive-even readback on the selected S-8 receiver tuples -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51

/-- The outer inputs give positive-even readback on every selected receiving tuple. -/
theorem s8PositiveEvenReadback_of_outerInputs {F : Family}
    {W : CoefficientRgCompactLiquidWeightSet}
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (S : S8Selection F W) (N : ℕ) : S8PositiveEvenReadback S N :=
  s8PositiveEven_of_outerInputs hL hP (S8ReceiverTuple S N)
    (fun _ x => s8DatumOfTuple S x) (fun _ _ => Classical.decPred _)

end TiltedIsing.Impl.RG.Packet3
