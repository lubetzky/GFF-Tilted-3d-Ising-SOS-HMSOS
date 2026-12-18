-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateRows
public import TiltedIsing.Impl.Transfer.InterfaceTranslateStackRelations

/-! # Stack translation with independently chosen pieces -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
variable {n a b : ℕ+} {φ : PeriodicTorusSurface n a b}

/-- Corresponding projected pieces transport the stack enlargement, including when their
planar row representatives were chosen independently. -/
theorem interfaceTranslateStack_of_projectedRelations
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hφ : IsMonotoneSurface φ.1) (v : Cube)
    (P P' : Finset (PeriodicTile n a b)) (p : ι → StackCoverPiece)
    (q : κ → StackCoverPiece) (f : ι → κ) (g : κ → ι) (L R : ℝ) (hL : 1 < L)
    (hP : P' = P.image (sosPeriodicTileTranslate n a b (-diagProj v)))
    (hp : ∀ i J, p i = .inr J → (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
      Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _))
    (hq : ∀ j K, q j = .inr K →
      (K.tiles : Set _) ⊆ surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ∧
      Set.InjOn (projectPeriodicTile n a b) (K.tiles : Set _))
    (he : ∀ i j, (j = f i ∨ i = g j) → projectedPieceTiles n a b (q j) =
      (projectedPieceTiles n a b (p i)).image
        (sosPeriodicTileTranslate n a b (-diagProj v))) :
    periodicStackEnlargement n a b (surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1)
        P' q L R =
      (sosPeriodicTileTranslate n a b (-diagProj v)) ''
        periodicStackEnlargement n a b (surfacePlaquetteImage φ.1) P p L R := by
  let t := sosPeriodicTileTranslate n a b (-diagProj v)
  apply interfaceTranslateStackEnlargement_of_pieceRelations t _ _ P P' p q f g L R hP he
  · intro i j hij
    rw [sosSmallLocality_retained_iff_projectedCard p L hL (fun i J h => (hp i J h).2),
      sosSmallLocality_retained_iff_projectedCard q L hL (fun i J h => (hq i J h).2),
      he i j hij, Finset.card_image_of_injective _ t.injective]
  · intro i j hij J K hi hk s
    apply interfaceTranslateTube_of_projectedTiles hφ v J K R (hp i J hi).1 (hq j K hk).1
    have h := he i j hij
    rw [hi, hk] at h
    ext x
    have hx := congrArg (fun F : Finset (PeriodicTile n a b) => x ∈ F) h
    simpa only [projectedPieceTiles, Finset.mem_image] using Iff.of_eq hx

/-- Existence of a projected counterpart in each direction is enough; the counterparts need
not be unique. This is useful for finite unions with independently chosen representatives. -/
theorem interfaceTranslateStack_of_projectedExistence
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hφ : IsMonotoneSurface φ.1) (v : Cube)
    (P P' : Finset (PeriodicTile n a b)) (p : ι → StackCoverPiece)
    (q : κ → StackCoverPiece) (L R : ℝ) (hL : 1 < L)
    (hP : P' = P.image (sosPeriodicTileTranslate n a b (-diagProj v)))
    (hp : ∀ i J, p i = .inr J → (J.tiles : Set _) ⊆ surfacePlaquetteImage φ.1 ∧
      Set.InjOn (projectPeriodicTile n a b) (J.tiles : Set _))
    (hq : ∀ j K, q j = .inr K →
      (K.tiles : Set _) ⊆ surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1 ∧
      Set.InjOn (projectPeriodicTile n a b) (K.tiles : Set _))
    (hf : ∀ i, ∃ j, projectedPieceTiles n a b (q j) =
      (projectedPieceTiles n a b (p i)).image
        (sosPeriodicTileTranslate n a b (-diagProj v)))
    (hg : ∀ j, ∃ i, projectedPieceTiles n a b (q j) =
      (projectedPieceTiles n a b (p i)).image
        (sosPeriodicTileTranslate n a b (-diagProj v))) :
    periodicStackEnlargement n a b (surfacePlaquetteImage (sosLocalitySurfaceShift v φ).1)
        P' q L R =
      (sosPeriodicTileTranslate n a b (-diagProj v)) ''
        periodicStackEnlargement n a b (surfacePlaquetteImage φ.1) P p L R := by
  let f : ι → κ := fun i => Classical.choose (hf i)
  let g : κ → ι := fun j => Classical.choose (hg j)
  apply interfaceTranslateStack_of_projectedRelations hφ v P P' p q f g L R hL hP hp hq
  intro i j hij
  rcases hij with h | h
  · subst j
    exact Classical.choose_spec (hf i)
  · subst i
    exact Classical.choose_spec (hg j)

end
end TiltedIsing.Impl.Transfer
