-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchEntropyMatrix
public import TiltedIsing.Impl.RG.SelectedPatchInteriorBudget
import Mathlib.Tactic

/-! # Actual residual-row budget of one entropy patch

See the proof of Proposition 5.5 [`prop:fat_pattern`]. The selected-patch carrier here is built from the
actual region. The `8L` residual-row bound is derived from its geometry.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Genuine geometric interior vertices are interior rows of the
actual selected-patch matrix, using surjectivity of its white enumeration. -/
theorem selectedPatchSupportOfEntropy_isInterior (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching) (i : Fin (entropyInteriorSize L T))
    (hi : ∀ r : Fin 3, lozengeNeighbor
      ((entropyInteriorEnumeration L T).black i).val r ∈ entropyInterior L T) :
    (selectedPatchSupportOfEntropy L T).IsInterior i := by
  let E := entropyInteriorEnumeration L T
  refine ⟨by simp [selectedPatchSupportOfEntropy], ?_⟩
  intro r
  have hb : (E.black i).val = blackVertex (E.black i).val.1 :=
    Prod.ext rfl (E.black i).property.2
  have hv : whiteVertex (honeycombNeighborCoord (E.black i).val.1 r) ∈ entropyInterior L T := by
    have hh := hi r
    rw [hb] at hh
    exact hh
  let j := E.white.symm ⟨whiteVertex (honeycombNeighborCoord (E.black i).val.1 r),hv,rfl⟩
  refine ⟨j,rfl,?_⟩
  change (E.white j).val.1 = honeycombNeighborCoord (E.black i).val.1 r
  exact congrArg (fun v : {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = false} => v.val.1)
    (E.white.apply_symm_apply _)

/-- The actual remaining minor after identity-row deletion has at
most `8L` rows. The estimate includes all boundary deletions and uses
no residual-size premise. -/
theorem selectedPatchSupportOfEntropy_residual_card_le (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching) :
    Fintype.card (selectedPatchSupportOfEntropy L T).Residual ≤ 8*L := by
  classical
  let E := entropyInteriorEnumeration L T
  let bad := (entropySquare L).filter (fun v => v.2 = true ∧
    ¬(v ∈ entropyInterior L T ∧ ∀ r : Fin 3, lozengeNeighbor v r ∈ entropyInterior L T))
  let f : (selectedPatchSupportOfEntropy L T).Residual → bad := fun i =>
    ⟨(E.black i.val).val, Finset.mem_filter.mpr
      ⟨((mem_entropyInterior L T _).mp (E.black i.val).property.1).1,
        (E.black i.val).property.2, fun hi => i.property
          (selectedPatchSupportOfEntropy_isInterior L T i.val hi.2)⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply E.black.injective
    exact Subtype.ext (congrArg (fun v : bad => v.val) hij)
  calc
    _ ≤ Fintype.card bad := Fintype.card_le_of_injective f hf
    _ = bad.card := Fintype.card_coe _
    _ ≤ 8*L := selectedPatch_noninterior_card_le L T true

/-- Gram–Hadamard bound for the actual surviving entropy-patch minor,
with its geometrically proved `O(L)` exponent. -/
theorem selectedPatchSupportOfEntropy_residual_det_le (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights) :
    ‖(selectedPatchResidualMatrix (selectedPatchSupportOfEntropy L T) w).det‖ ≤
      max 1 (3 * fatPatternGramConstant w) ^ (8*L) := by
  exact (selectedPatchResidual_det_le _ w).trans
    (pow_le_pow_right₀ (le_max_left _ _) (selectedPatchSupportOfEntropy_residual_card_le L T))

end TiltedIsing.Impl.RG
