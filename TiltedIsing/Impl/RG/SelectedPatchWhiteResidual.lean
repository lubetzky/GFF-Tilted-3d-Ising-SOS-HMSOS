-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchGridCopies
public import TiltedIsing.Impl.RG.SelectedPatchFill
public import TiltedIsing.Impl.RG.SelectedPatchDual
import Mathlib.Tactic

/-! # Residual count for the transposed black forms

§5.3 [`sec:first-integration`]: `K_Iᵀ` acts on black fields,
so the exceptional forms are indexed by white columns. The count here
is proved for that actual transpose convention.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

theorem selectedPatchSupport_ext {n t : ℕ} (S T : SelectedPatchSupport n t)
    (hb : S.black = T.black) (hw : S.white = T.white) (hp : S.patch = T.patch) : S = T := by
  cases S
  cases T
  cases hb
  cases hw
  cases hp
  rfl

theorem selectedPatch_neighbor_neg (x : HexCoord) (r : Fin 3) :
    honeycombNeighborCoord (-x) r = -honeycombWhiteNeighborCoord x r := by
  fin_cases r <;> simp [honeycombNeighborCoord,honeycombWhiteNeighborCoord] <;> abel

theorem selectedPatchSupportOfEntropy_isWhiteInterior (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching) (i : Fin (entropyInteriorSize L T))
    (hi : ∀ r : Fin 3, lozengeNeighbor
      ((entropyInteriorEnumeration L T).white i).val r ∈ entropyInterior L T) :
    (selectedPatchSupportOfEntropy L T).IsWhiteInterior i := by
  let E := entropyInteriorEnumeration L T
  refine ⟨by simp [SelectedPatchSupport.dual,selectedPatchSupportOfEntropy],?_⟩
  intro r
  have hw : (E.white i).val = whiteVertex (E.white i).val.1 :=
    Prod.ext rfl (E.white i).property.2
  have hv : blackVertex (honeycombWhiteNeighborCoord (E.white i).val.1 r) ∈ entropyInterior L T := by
    have hh := hi r
    rw [hw] at hh
    exact hh
  let j := E.black.symm ⟨blackVertex (honeycombWhiteNeighborCoord (E.white i).val.1 r),hv,rfl⟩
  refine ⟨j,rfl,?_⟩
  change -(E.black j).val.1 = honeycombNeighborCoord (-(E.white i).val.1) r
  rw [selectedPatch_neighbor_neg]
  exact congrArg Neg.neg (congrArg
    (fun v : {v : HexVertex // v ∈ entropyInterior L T ∧ v.2 = true} => v.val.1)
    (E.black.apply_symm_apply _))

/-- The local `8L` budget for the actual transposed black forms. -/
theorem selectedPatchSupportOfEntropy_white_residual_card_le (L : ℕ)
    (T : Dimers.PlaneHoneycombMatching) :
    Fintype.card (selectedPatchSupportOfEntropy L T).dual.Residual ≤ 8*L := by
  let E := entropyInteriorEnumeration L T
  let bad := (entropySquare L).filter (fun v => v.2 = false ∧
    ¬(v ∈ entropyInterior L T ∧ ∀ r : Fin 3, lozengeNeighbor v r ∈ entropyInterior L T))
  let f : (selectedPatchSupportOfEntropy L T).dual.Residual → bad := fun i =>
    ⟨(E.white i.val).val,Finset.mem_filter.mpr
      ⟨((mem_entropyInterior L T _).mp (E.white i.val).property.1).1,
        (E.white i.val).property.2,fun hi => i.property
          (selectedPatchSupportOfEntropy_isWhiteInterior L T i.val hi.2)⟩⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply E.white.injective
    exact Subtype.ext (congrArg (fun v : bad => v.val) hij)
  calc
    _ ≤ Fintype.card bad := Fintype.card_le_of_injective f hf
    _ = bad.card := Fintype.card_coe _
    _ ≤ 8*L := selectedPatch_noninterior_card_le L T false

theorem selectedPatch_copies_dual {n t : ℕ} (S : SelectedPatchSupport n 1)
    (a : Fin t → HexCoord)
    (hb : ∀ p q, p ≠ q → ∀ i j, S.black i+a p ≠ S.black j+a q)
    (hw : ∀ p q, p ≠ q → ∀ i j, S.white i+a p ≠ S.white j+a q) :
    (S.copies a hb hw).dual = S.dual.copies (fun p => -a p)
      (fun p q hp i j h => hw p q hp i j (neg_injective (by simpa [SelectedPatchSupport.dual,add_comm] using h)))
      (fun p q hp i j h => hb p q hp i j (neg_injective (by simpa [SelectedPatchSupport.dual,add_comm] using h))) := by
  apply selectedPatchSupport_ext
  · funext i
    simp [SelectedPatchSupport.dual,SelectedPatchSupport.copies,add_comm]
  · funext i
    simp [SelectedPatchSupport.dual,SelectedPatchSupport.copies,add_comm]
  · rfl

theorem selectedPatch_join_dual {n m t u : ℕ}
    (S : SelectedPatchSupport n t) (T : SelectedPatchSupport m u)
    (hb : ∀ i j, S.black i ≠ T.black j) (hw : ∀ i j, S.white i ≠ T.white j) :
    (S.join T hb hw).dual = S.dual.join T.dual
      (fun i j h => hw i j (neg_injective h)) (fun i j h => hb i j (neg_injective h)) := by
  apply selectedPatchSupport_ext
  · funext i
    cases i using Fin.addCases <;> simp [SelectedPatchSupport.dual,SelectedPatchSupport.join]
  · funext i
    cases i using Fin.addCases <;> simp [SelectedPatchSupport.dual,SelectedPatchSupport.join]
  · rfl

theorem selectedPatch_residual_card_of_no_patches {n t : ℕ}
    (S : SelectedPatchSupport n t) (hp : ∀ i, S.patch i = none) : Fintype.card S.Residual = n := by
  have hi : ∀ i, ¬S.IsInterior i := fun i h => h.1 (hp i)
  simp only [SelectedPatchSupport.Residual,hi,not_false_eq_true,Fintype.card_subtype_true,Fintype.card_fin]

theorem selectedPatchIdentitySupport_white_residual_card (B W : Finset HexCoord)
    (hBW : B.card = W.card) :
    Fintype.card (selectedPatchIdentitySupport B W hBW).dual.Residual = B.card :=
  selectedPatch_residual_card_of_no_patches _ (fun _ => rfl)

theorem selectedPatchSupportOnGrid_white_residual_card_le (L : ℕ+) (o : HexCoord)
    (Q : Finset HexCoord) (T : Dimers.PlaneHoneycombMatching) :
    Fintype.card (selectedPatchSupportOnGrid L o Q T).dual.Residual ≤ 8*(L : ℕ)*Q.card := by
  unfold selectedPatchSupportOnGrid
  rw [selectedPatch_copies_dual]
  apply (selectedPatch_copies_residual_card_le _ _ _ _).trans
  simpa only [Fintype.card_coe] using Nat.mul_le_mul_right (Fintype.card Q)
    (selectedPatchSupportOfEntropy_white_residual_card_le L T)

/-- Filling contributes only the unchanged complement to the white
exceptional budget, just as for the row residual. -/
theorem selectedPatch_fill_white_residual_card_le {n t : ℕ} (S : SelectedPatchSupport n t)
    (B W : Finset HexCoord) (hBW : B.card = W.card)
    (hB : ∀ i, S.black i ∈ B) (hW : ∀ i, S.white i ∈ W) :
    Fintype.card (S.fill B W hBW hB hW).dual.Residual ≤
      Fintype.card S.dual.Residual+(B \ Finset.univ.image S.black).card := by
  unfold SelectedPatchSupport.fill
  rw [selectedPatch_join_dual]
  apply (selectedPatch_join_residual_card_le _ _ _ _).trans
  rw [selectedPatchIdentitySupport_white_residual_card]

end TiltedIsing.Impl.RG
