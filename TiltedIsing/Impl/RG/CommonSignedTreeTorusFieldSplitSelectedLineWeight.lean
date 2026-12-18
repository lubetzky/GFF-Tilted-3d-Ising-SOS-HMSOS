-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBareLineMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedTuple

/-! # Weighted selected lines with a general emitted field assignment -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- The product of shortest-displacement reserves along the selected
lines. Both the residual and emitted assignment use the unweighted
covariance and retained wave in the original row. -/
@[expose] noncomputable def physicalFieldCoordinateLineWeight
    {V : Type*} [Fintype V] [LinearOrder V] {N n : ℕ}
    (a : GaussianOccurrenceFamily V N) (colour : Fin N → Bool) (weight : Fin N → Fin N → ℝ)
    (i : TorusFirstStepBBFCoordinateIndex (d := n) a colour) : ℝ :=
  let role := firstTreeChoiceRole colour i.1.val
  let h := i.2.2.1.val
  let b := firstTreeRoleBlackSlot role i.1.property
  let w := firstTreeRoleWhiteSlot role i.1.property
  ∏ l : Fin i.2.1.val.toList.length, weight
    (b (jetKernelOneStepHistoryBlackEmbedding h l))
    (w (jetKernelOneStepHistoryWhiteEmbedding h l))

/-- Moving the selected line weight inside its product leaves the
absolute native residual and the complete emitted factor unchanged. -/
theorem physicalFieldCoordinateLineWeight_mul_norm
    {V : Type*} [Fintype V] [LinearOrder V] {N n : ℕ}
    (a : GaussianOccurrenceFamily V N) (colour : Fin N → Bool) (weight : Fin N → Fin N → ℝ)
    (hweight : ∀ i j, 0 ≤ weight i j) (C : Matrix (Fin N) (Fin N) ℂ)
    (wave : Fin N → GeneratorSpace n) (out : Finset (Fin (2*n)))
    (i : TorusFirstStepBBFCoordinateIndex (d := n) a colour) :
    let Cw : Matrix (Fin N) (Fin N) ℂ := fun a b => (weight a b : ℂ) * C a b
    physicalFieldCoordinateLineWeight a colour weight i *
      ‖torusFirstStepBBFCoordinateEntry C a colour id id wave out i‖ =
      physicalFieldBareWeightedCoordinateMass C Cw a colour wave out i := by
  intro Cw
  rw [← physicalFieldBareWeightedCoordinateMass_self_eq_norm]
  unfold physicalFieldBareWeightedCoordinateMass
  dsimp only
  let h := i.2.2.1.val
  let r := firstTreeChoiceRole colour i.1.val
  let b := firstTreeRoleBlackSlot r i.1.property
  let w := firstTreeRoleWhiteSlot r i.1.property
  have hprod := norm_selectedLines_mul_weights h (C.submatrix b w)
    (fun a b' => weight (b a) (w b')) (fun _ _ => hweight _ _)
  unfold physicalFieldCoordinateLineWeight
  rw [← mul_assoc, ← mul_assoc]
  congr 2

end TiltedIsing.Impl.RG.Packet3

