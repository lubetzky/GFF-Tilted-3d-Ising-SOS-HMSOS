-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageSlotProduct
public import TiltedIsing.Impl.RG.TorusFirstStepImageIdentification
import Mathlib.Tactic

/-! # Translation of the twist gauge on an actual balanced output word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

private theorem moving_externalColourFactors_prod
    {V : Type*} [Fintype V] [LinearOrder V] (n : V → ℕ)
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))))
    (c : ℂ) (hc : c ≠ 0) :
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    ∀ hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack,
    (∏ j, if (label (firstTreeRoleExternalSlot role hbal j)).2 then c⁻¹ else c) = 1 := by
  intro label role hbal
  let value (l : FirstTreePatchLabel n) := if l.2 then c⁻¹ else c
  have hfull : (∏ s, value (label s)) = 1 := by
    rw [firstTreePatchWord_prod_label]
    simp [value, inv_mul_cancel₀ hc]
  have hb i : (label (firstTreeRoleBlackSlot role hbal i)).2 = true :=
    firstTreeChoiceRole_fastBlack _ P _ (firstTreeRoleBlackSlot_role role hbal i)
  have hw i : (label (firstTreeRoleWhiteSlot role hbal i)).2 = false :=
    firstTreeChoiceRole_fastWhite _ P _ (firstTreeRoleWhiteSlot_role role hbal i)
  have hfast : (∏ _ : Fin (firstTreeRoleCount role .fastBlack), c⁻¹) *
      (∏ _ : Fin (firstTreeRoleCount role .fastBlack), c) = 1 := by
    rw [← Finset.prod_mul_distrib]
    simp [inv_mul_cancel₀ hc]
  have h := firstTreeRole_prod_slots role hbal (value ∘ label)
  simp only [Function.comp_apply, value, hb, hw, Bool.false_eq_true, ite_true, ite_false] at h
  rw [hfast, one_mul] at h
  exact h.trans hfull

/-- Translating all physical outputs of a balanced canonical choice
leaves the product of their local vertex phases invariant. The
complete words contribute equally many slots of both colours, and the
fast black and white blocks removed from them have equal length
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBalancedVertexPhase_prod_translate
    {V : Type*} [Fintype V] [LinearOrder V] (n : V → ℕ)
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))))
    (y : Fin 3 → ℂ) (z : HexCoord) :
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    ∀ hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack,
    let slot j := label (firstTreeRoleExternalSlot role hbal j)
    ∀ x : Fin (firstTreeRoleCount role .external) → HexCoord,
    (∏ j, torusFirstStepImageVertexPhase y (x j + z, !(slot j).2)) =
      ∏ j, torusFirstStepImageVertexPhase y (x j, !(slot j).2) := by
  intro label role hbal slot x
  let R := torusFirstStepModeCoordinates
  let τ := torusFirstStepOrientationCharacter y
  let c := τ (R z)
  have hc : c ≠ 0 := norm_ne_zero_iff.mp (by
    rw [show ‖c‖ = 1 from torusFirstStepOrientationCharacter_norm y _]
    exact one_ne_zero)
  have hfactor (a : HexCoord) (b : Bool) :
      torusFirstStepImageVertexPhase y (a + z, !b) =
        torusFirstStepImageVertexPhase y (a, !b) * (if b then c⁻¹ else c) := by
    cases b
    · change (-1 : ℂ) * (torusFirstStepModeGauge y * τ (R (a + z))) =
        (-1) * (torusFirstStepModeGauge y * τ (R a)) * c
      rw [map_add R, AddChar.map_add_eq_mul]
      dsimp only [c]
      ring
    · change (1 : ℂ) * (τ (R (a + z)))⁻¹ = 1 * (τ (R a))⁻¹ * c⁻¹
      rw [map_add R, AddChar.map_add_eq_mul, mul_inv]
      simp only [c, one_mul]
  simp_rw [hfactor, Finset.prod_mul_distrib]
  rw [show (∏ j, if (slot j).2 then c⁻¹ else c) = 1 from
    moving_externalColourFactors_prod n P c hc hbal, mul_one]

/-- The boundary characters on the lifted output word also transport
the phase to a reanchored window. The common translation therefore
introduces no new character factor, and a pinned zero-image first
slot contributes the unit character (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingBalancedVertexPhase_prod_reanchor
    (T : RGTorusShape) {V : Type*} [Fintype V] [LinearOrder V] (n : V → ℕ)
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot (firstTreePatchWord n)))))
    (y : Fin 3 → ℂ) (z : HexCoord) :
    let label := firstTreeInputSlotLabel (firstTreePatchWord n)
    let role := firstTreeChoiceRole (fun j => (label j).2) P
    ∀ hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack,
    let k := firstTreeRoleCount role .external
    let colour j := !(label (firstTreeRoleExternalSlot role hbal j)).2
    ∀ (x : Fin k → HexCoord) (δ : Fin k → rgPeriodLattice T.basis),
    (∏ j, torusFirstStepImageVertexPhase y (x j + (δ j).val + z, colour j)) *
      (∏ j, torusFirstStepImageBoundaryCharacter T y (colour j) (δ j)) =
      ∏ j, torusFirstStepImageVertexPhase y (x j, colour j) := by
  intro label role hbal k colour x δ
  have ht : (∏ j, torusFirstStepImageVertexPhase y (x j + (δ j).val + z, colour j)) =
      ∏ j, torusFirstStepImageVertexPhase y (x j + (δ j).val, colour j) :=
    lastMode_movingBalancedVertexPhase_prod_translate n P y z hbal (fun j => x j + (δ j).val)
  rw [ht, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [torusFirstStepImageVertexPhase, mul_assoc, torusFirstStepLocalGauge_add_period]

end TiltedIsing.Impl.Transfer
