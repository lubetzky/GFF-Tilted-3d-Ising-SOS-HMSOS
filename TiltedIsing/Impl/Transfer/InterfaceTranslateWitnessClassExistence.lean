-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessClasses
public import TiltedIsing.Impl.Transfer.InterfaceTranslateThirdHeights

/-! # Witness classes from two-sided row correspondence -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Two-sided existence of class-preserving projected row counterparts suffices to
transport each witness class; the counterparts need not be unique. -/
theorem interfaceWitness_class_shift_of_rowExistence
    {n a b : ℕ+} {ι κ : Type*} [Fintype ι] [Fintype κ]
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1)
    (v : Cube) (rows : ι → StraightRow) (rows' : κ → StraightRow)
    (p : Fin 3 × Fin 3) (R : ℝ)
    (hrows : ∀ i, ((rows i).tiles : Set _) ⊆ surfacePlaquetteImage φ.1)
    (hrows' : ∀ j, ((rows' j).tiles : Set _) ⊆
      surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1)
    (hf : ∀ i, ∃ j, rowClass (rows' j) = rowClass (rows i) ∧
      (rows' j).tiles.image (projectPeriodicTile n a b) =
        ((rows i).tiles.image (projectPeriodicTile n a b)).image
          (sosPeriodicTileTranslate n a b (-diagProj v)))
    (hg : ∀ j, ∃ i, rowClass (rows' j) = rowClass (rows i) ∧
      (rows' j).tiles.image (projectPeriodicTile n a b) =
        ((rows i).tiles.image (projectPeriodicTile n a b)).image
          (sosPeriodicTileTranslate n a b (-diagProj v))) :
    projectedTubeClassTiles n a b (surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1)
      rows' p R =
      (projectedTubeClassTiles n a b (surfacePlaquetteImage φ.1) rows p R).map
        (sosPeriodicTileTranslate n a b (-diagProj v)).toEmbedding := by
  let f : ι → κ := fun i => Classical.choose (hf i)
  let g : κ → ι := fun j => Classical.choose (hg j)
  apply interfaceWitness_class_shift_of_projectedRows hφ v rows rows' f g p R hrows hrows'
  · intro i j hij
    rcases hij with h | h
    · subst j
      exact (Classical.choose_spec (hf i)).1
    · subst i
      exact (Classical.choose_spec (hg j)).1
  · intro i j hij
    rcases hij with h | h
    · subst j
      exact (Classical.choose_spec (hf i)).2
    · subst i
      exact (Classical.choose_spec (hg j)).2

/-- Third-stage wall classes depend only on the kind, even when the chosen
slot representative and surface change. -/
theorem interfaceThirdPiece_rowClass {n a b : ℕ+}
    (σ τ : Cube → Bool) (s t : VSlot n a b) (k : Fin 3)
    (J K : StraightRow) (hJ : thirdPieceOf σ (s, k) = .inr J)
    (hK : thirdPieceOf τ (t, k) = .inr K) : rowClass K = rowClass J := by
  by_cases hk : k = 0
  · simp [thirdPieceOf, hk] at hJ
  · have hJ' : verticalWallRow σ (slotRep s) (kindWall k) = J := by
      simpa [thirdPieceOf, hk] using hJ
    have hK' : verticalWallRow τ (slotRep t) (kindWall k) = K := by
      simpa [thirdPieceOf, hk] using hK
    subst J
    subst K
    rfl

end
end TiltedIsing.Impl.Transfer
