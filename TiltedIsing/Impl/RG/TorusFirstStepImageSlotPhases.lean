-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedExternal
import Mathlib.Tactic

/-! # Slot phases of the zero images

The zero images of the fast lines (`torusFirstStep_projectedSelectedFast_images`)
and of the external lines (`torusFirstStep_projectedExternal_zeroImage`) are the
planar entries of the lifted configuration times unit phases. This file shows
that these phases are products of one phase per SLOT (a white row or a black
column of an input) and, for an external line, the inverse local gauge of the
lifted output leg (`torusFirstStepLocalGauge`, the gauge of the torus row phase).
Every slot of a BBF summand occurs exactly once, as a row, a column or an
external label, so the slot phases of a summand multiply to the product over all
slots, and this product does not depend on the lift of the inputs
(`torusFirstStep_slotPhase_prod_lift`): each input has as many white as black
slots. This is the phase bookkeeping of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] ("multiplied by unit
phases") for the comparison of the principal images with the planar summands.
-/

public section
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The unit phase of one slot of an input lifted by `zv`: the inverse character
of the lifted white site for a white slot, and the character of the lift times
the column phase for a black slot. -/
@[expose] noncomputable def torusFirstStepSlotPhase (y : Fin 3 → ℂ) {n t : ℕ}
    (S : SelectedPatchSupport n t) (zv : HexCoord) (i : Fin n) (white : Bool) : ℂ :=
  if white then (torusFirstStepOrientationCharacter y
      (torusFirstStepModeCoordinates (S.white i + zv)))⁻¹
  else torusFirstStepOrientationCharacter y (torusFirstStepModeCoordinates zv) *
    torusFirstStepProjectedColumnPhase y S i

theorem torusFirstStepSlotPhase_norm (y : Fin 3 → ℂ) {n t : ℕ}
    (S : SelectedPatchSupport n t) (zv : HexCoord) (i : Fin n) (white : Bool) :
    ‖torusFirstStepSlotPhase y S zv i white‖ = 1 := by
  unfold torusFirstStepSlotPhase
  split <;> simp [torusFirstStepOrientationCharacter_norm, torusFirstStepProjectedColumnPhase_norm]

/-- **Fast zero images.** The phase of the zero image of the fast line from
the black column `j` of an input lifted by `zj` to the white row `i` of an input
lifted by `zi` is the product of the two slot phases. -/
theorem torusFirstStep_fastZeroImagePhase_eq_slotPhase (y : Fin 3 → ℂ) {n t n' t' : ℕ}
    (Si : SelectedPatchSupport n t) (zi : HexCoord) (i : Fin n)
    (Sj : SelectedPatchSupport n' t') (zj : HexCoord) (j : Fin n') :
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    (τ (R ((Si.translate zi).white i)))⁻¹ * τ (R zj) * torusFirstStepProjectedColumnPhase y Sj j =
      torusFirstStepSlotPhase y Si zi i true * torusFirstStepSlotPhase y Sj zj j false := by
  intro τ R
  unfold torusFirstStepSlotPhase
  simp only [ite_true, Bool.false_eq_true, ite_false]
  change (τ (R (Si.white i + zi)))⁻¹ * τ (R zj) * _ = _
  ring

/-- **External zero images.** The phase of the zero external image is the slot
phase times the inverse local gauge of the output leg, whose colour is the one
the slot couples to (white slots to white legs, black slots to black legs). -/
theorem torusFirstStep_externalZeroImagePhase_eq_slotPhase (y : Fin 3 → ℂ) {n t : ℕ}
    (S : SelectedPatchSupport n t) (zv : HexCoord) (i : Fin n) (white : Bool) (o : HexCoord) :
    torusFirstStepProjectedExternalPhase y S zv i white o =
      torusFirstStepSlotPhase y S zv i white * (torusFirstStepLocalGauge y (o, !white))⁻¹ := by
  have hg : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  unfold torusFirstStepProjectedExternalPhase torusFirstStepSlotPhase torusFirstStepLocalGauge
  cases white
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, mul_inv_rev]
    ring
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, inv_inv]

/-- **The slot phases of an input do not depend on its lift.** The product of
the phases of all white and black slots of an input lifted by `zv` is the product
for the unlifted input: the characters of the lift cancel between the `n` white
and the `n` black slots. -/
theorem torusFirstStep_slotPhase_prod_lift (y : Fin 3 → ℂ) {n t : ℕ}
    (S : SelectedPatchSupport n t) (zv : HexCoord) :
    (∏ i, torusFirstStepSlotPhase y S zv i true * torusFirstStepSlotPhase y S zv i false) =
      ∏ i, torusFirstStepSlotPhase y S 0 i true * torusFirstStepSlotPhase y S 0 i false := by
  apply Finset.prod_congr rfl
  intro i _
  have hτ (u : HexCoord) : torusFirstStepOrientationCharacter y u ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [torusFirstStepOrientationCharacter_norm]; exact one_ne_zero)
  unfold torusFirstStepSlotPhase
  simp only [ite_true, Bool.false_eq_true, ite_false, add_zero, map_zero,
    AddChar.map_zero_eq_one, one_mul, map_add, AddChar.map_add_eq_mul, mul_inv_rev]
  have h := hτ (torusFirstStepModeCoordinates zv)
  field_simp

end TiltedIsing.Impl.RG
