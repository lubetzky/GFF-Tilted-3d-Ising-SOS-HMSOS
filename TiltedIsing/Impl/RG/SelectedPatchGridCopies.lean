-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchGridComplete
public import TiltedIsing.Impl.RG.SelectedPatchCopies
import Mathlib.Tactic

/-! # Place and assemble actual entropy patches on the retained grid

See the proof of Proposition 5.5 [`prop:fat_pattern`]. The disjointness needed by the matrix assembly is
proved from the half-open grid. Both colors of the resulting support
lie in the original support when the squares are retained there.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Translation placing the unanchored entropy square at grid index `q`. -/
@[expose] def selectedPatchGridOrigin (L : ℕ) (o q : HexCoord) : HexCoord :=
  (o.1+(L : ℤ)*q.1,o.2+(L : ℤ)*q.2)

theorem selectedPatch_entropySquare_translate (L : ℕ) (o q : HexCoord) (v : HexVertex)
    (hv : v ∈ entropySquare L) :
    translateHex (selectedPatchGridOrigin L o q) v ∈ selectedPatchGridSquare L o q := by
  rw [mem_selectedPatchGridSquare]
  have hv' := (mem_entropySquare_iff L v).mp hv
  dsimp [translateHex,selectedPatchGridOrigin]
  rcases hv' with ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

theorem selectedPatch_entropyBlack_mem_square (L : ℕ) (T : Dimers.PlaneHoneycombMatching)
    (i : Fin (entropyInteriorSize L T)) :
    blackVertex ((selectedPatchSupportOfEntropy L T).black i) ∈ entropySquare L := by
  let v := (entropyInteriorEnumeration L T).black i
  have he : v.val = blackVertex v.val.1 := Prod.ext rfl v.property.2
  have hv := ((mem_entropyInterior L T v.val).mp v.property.1).1
  rw [he] at hv
  exact hv

theorem selectedPatch_entropyWhite_mem_square (L : ℕ) (T : Dimers.PlaneHoneycombMatching)
    (i : Fin (entropyInteriorSize L T)) :
    whiteVertex ((selectedPatchSupportOfEntropy L T).white i) ∈ entropySquare L := by
  let v := (entropyInteriorEnumeration L T).white i
  have he : v.val = whiteVertex v.val.1 := Prod.ext rfl v.property.2
  have hv := ((mem_entropyInterior L T v.val).mp v.property.1).1
  rw [he] at hv
  exact hv

/-- Distinct grid cells separate translates of every vertex family
lying in the local entropy square. This applies separately to each color. -/
theorem selectedPatch_grid_separates (L : ℕ+) (o : HexCoord) {n t : ℕ}
    (q : Fin t → HexCoord) (hq : Function.Injective q)
    (b : Fin n → HexCoord) (c : Bool)
    (hlocal : ∀ i, (b i,c) ∈ entropySquare L) :
    ∀ p r, p ≠ r → ∀ i j,
      b i+selectedPatchGridOrigin L o (q p) ≠ b j+selectedPatchGridOrigin L o (q r) := by
  intro p r hpr i j he
  have hi := selectedPatch_entropySquare_translate L o (q p) (b i,c) (hlocal i)
  have hj := selectedPatch_entropySquare_translate L o (q r) (b j,c) (hlocal j)
  have hd := selectedPatchGridSquare_disjoint L L.pos o (q p) (q r) (fun h => hpr (hq h))
  have hv : translateHex (selectedPatchGridOrigin L o (q p)) (b i,c) =
      translateHex (selectedPatchGridOrigin L o (q r)) (b j,c) := Prod.ext he rfl
  exact Finset.disjoint_left.mp hd hi (hv.symm ▸ hj)

/-- The actual many-patch support on the finite retained grid. Its
coordinate injections follow from geometric disjointness of squares. -/
@[expose] noncomputable def selectedPatchSupportOnGrid (L : ℕ+) (o : HexCoord)
    (Q : Finset HexCoord) (T : Dimers.PlaneHoneycombMatching) :
    SelectedPatchSupport (entropyInteriorSize L T * Fintype.card Q) (Fintype.card Q) :=
  let q : Fin (Fintype.card Q) → HexCoord := fun p => ((Fintype.equivFin Q).symm p).val
  let hq : Function.Injective q := Subtype.val_injective.comp (Fintype.equivFin Q).symm.injective
  (selectedPatchSupportOfEntropy L T).copies
    (fun p => selectedPatchGridOrigin L o (q p))
    (selectedPatch_grid_separates L o q hq _ true (selectedPatch_entropyBlack_mem_square L T))
    (selectedPatch_grid_separates L o q hq _ false (selectedPatch_entropyWhite_mem_square L T))

/-- The assembled determinant and residual-row bounds require no
disjointness premise: placement on the actual grid supplies it. -/
theorem selectedPatchSupportOnGrid_estimate_of_gain (L : ℕ+) (o : HexCoord)
    (Q : Finset HexCoord) (T : Dimers.PlaneHoneycombMatching) (w : LiquidHoneycombWeights)
    (δ : ℝ) (hgain : Real.exp ((freeDimerPressure w-δ)*(L : ℝ)^2) ≤
      ‖(selectedPatchMatrix (selectedPatchSupportOfEntropy L T) w).det‖) :
    Real.exp ((freeDimerPressure w-δ)*(L : ℝ)^2*Q.card) ≤
      ‖(selectedPatchMatrix (selectedPatchSupportOnGrid L o Q T) w).det‖ ∧
    Fintype.card (selectedPatchSupportOnGrid L o Q T).Residual ≤ 8*(L : ℕ)*Q.card := by
  let q : Fin (Fintype.card Q) → HexCoord := fun p => ((Fintype.equivFin Q).symm p).val
  have hq : Function.Injective q := Subtype.val_injective.comp (Fintype.equivFin Q).symm.injective
  have h := selectedPatchEntropyCopies_estimate_of_gain L (Fintype.card Q) T
    (fun p => selectedPatchGridOrigin L o (q p))
    (selectedPatch_grid_separates L o q hq _ true (selectedPatch_entropyBlack_mem_square L T))
    (selectedPatch_grid_separates L o q hq _ false (selectedPatch_entropyWhite_mem_square L T))
    w δ hgain
  convert h using 1 <;> (try simp only [Fintype.card_coe]) <;> rfl

/-- The residual count on an actual grid does not require a determinant
gain or an external probabilistic input. -/
theorem selectedPatchSupportOnGrid_residual_card_le (L : ℕ+) (o : HexCoord)
    (Q : Finset HexCoord) (T : Dimers.PlaneHoneycombMatching) :
    Fintype.card (selectedPatchSupportOnGrid L o Q T).Residual ≤ 8*(L : ℕ)*Q.card := by
  let q : Fin (Fintype.card Q) → HexCoord := fun p => ((Fintype.equivFin Q).symm p).val
  have hq : Function.Injective q := Subtype.val_injective.comp (Fintype.equivFin Q).symm.injective
  have h := (selectedPatch_copies_residual_card_le (selectedPatchSupportOfEntropy L T)
    (fun p => selectedPatchGridOrigin L o (q p))
    (selectedPatch_grid_separates L o q hq _ true (selectedPatch_entropyBlack_mem_square L T))
    (selectedPatch_grid_separates L o q hq _ false (selectedPatch_entropyWhite_mem_square L T))).trans
    (Nat.mul_le_mul_right (Fintype.card Q) (selectedPatchSupportOfEntropy_residual_card_le L T))
  convert h using 1 <;> (try simp only [Fintype.card_coe]) <;> rfl

theorem selectedPatchSupportOnGrid_black_mem (L : ℕ+) (o : HexCoord)
    (Q : Finset HexCoord) (T : Dimers.PlaneHoneycombMatching)
    (i : Fin (entropyInteriorSize L T * Fintype.card Q)) :
    blackVertex ((selectedPatchSupportOnGrid L o Q T).black i) ∈
      Q.biUnion (selectedPatchGridSquare L o) := by
  let ip : Fin (entropyInteriorSize L T) × Fin (Fintype.card Q) := finProdFinEquiv.symm i
  let q := (Fintype.equivFin Q).symm ip.2
  apply Finset.mem_biUnion.mpr
  refine ⟨q.val,q.property,?_⟩
  exact selectedPatch_entropySquare_translate L o q.val _
    (selectedPatch_entropyBlack_mem_square L T ip.1)

theorem selectedPatchSupportOnGrid_white_mem (L : ℕ+) (o : HexCoord)
    (Q : Finset HexCoord) (T : Dimers.PlaneHoneycombMatching)
    (i : Fin (entropyInteriorSize L T * Fintype.card Q)) :
    whiteVertex ((selectedPatchSupportOnGrid L o Q T).white i) ∈
      Q.biUnion (selectedPatchGridSquare L o) := by
  let ip : Fin (entropyInteriorSize L T) × Fin (Fintype.card Q) := finProdFinEquiv.symm i
  let q := (Fintype.equivFin Q).symm ip.2
  apply Finset.mem_biUnion.mpr
  refine ⟨q.val,q.property,?_⟩
  exact selectedPatch_entropySquare_translate L o q.val _
    (selectedPatch_entropyWhite_mem_square L T ip.1)

end TiltedIsing.Impl.RG
