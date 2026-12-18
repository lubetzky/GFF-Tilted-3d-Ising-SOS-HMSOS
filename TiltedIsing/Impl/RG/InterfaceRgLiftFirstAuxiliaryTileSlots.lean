-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRetainedSlots
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryBlockTiles

/-! # Exact torus tile sets in the copied retained slots -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- Occupied slots in an actual retained orbit mask. -/
abbrev AuxiliaryLiftFirstOccupiedSlots {L : Type} [AddCommGroup L]
    (G : L →+ Cube) (i : Fin 3) (V : Set (CylOrientedFace G)) :=
  Set.range (fun f : ↥V => cylLiftFirstFaceIndex G i f.val)

/-- Torus tiles read from the full retained slot, with all of its face orbits. -/
def auxiliaryLiftFirstSlotTiles (S : InterfaceMatchingSector) (i : Fin 3)
    (V : Set (CylOrientedFace (auxiliaryPeriodMap S)))
    (j : CylAxisSquareTorus (auxiliaryPeriodMap S) i × Fin 3) :
    Set (PeriodicTile S.n S.Θ₁ S.Θ₂) :=
  let G := auxiliaryPeriodMap S
  (fun f : OrientedReferenceFace => projectPeriodicTile S.n S.Θ₁ S.Θ₂ (plaquetteEdge f.1.1 f.1.2)) ''
    {f | cylOrientedFace G f ∈ V ∧ cylLiftFirstFaceIndex G i (cylOrientedFace G f) = j}

private theorem occupiedSlots_eq_range {L : Type} [AddCommGroup L]
    (G : L →+ Cube) (i : Fin 3) (F : Set OrientedReferenceFace) :
    AuxiliaryLiftFirstOccupiedSlots G i (cylOrientedFace G '' F) =
      Set.range (fun f : ↥F => cylLiftFirstFaceIndex G i (cylOrientedFace G f.val)) := by
  ext j
  constructor
  · rintro ⟨⟨q, f, hf, rfl⟩, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨⟨_, f, hf, rfl⟩, rfl⟩

private theorem slotTiles_eq_image_of_lift (S : InterfaceMatchingSector) (i : Fin 3)
    (F : Set OrientedReferenceFace) (j : CylAxisSquareTorus (auxiliaryPeriodMap S) i × Fin 3) :
    let G := auxiliaryPeriodMap S
    auxiliaryLiftFirstSlotTiles S i (cylOrientedFace G '' F) j =
      projectPeriodicTile S.n S.Θ₁ S.Θ₂ ''
        {z | ∃ f : ↥F, cylLiftFirstFaceIndex G i (cylOrientedFace G f.val) = j ∧
          plaquetteEdge f.val.1.1 f.val.1.2 = z} := by
  intro G
  ext q
  constructor
  · rintro ⟨f, ⟨⟨g, hg, he⟩, hj⟩, rfl⟩
    refine ⟨plaquetteEdge g.1.1 g.1.2, ⟨⟨g, hg⟩, ?_, rfl⟩, liftFirst_tile_of_orbit_eq g f he⟩
    exact (congrArg (cylLiftFirstFaceIndex G i) he).trans hj
  · rintro ⟨_, ⟨⟨f, hf⟩, hi, rfl⟩, rfl⟩
    exact ⟨f, ⟨⟨f, hf, rfl⟩, hi⟩, rfl⟩

/-- The actual occupied quotient slots have a bijection preserving exact
torus tile sets of every slot, even when the two transverse tori differ. -/
theorem liftFirst_retainedSlots_tileEquiv {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n a b)) (i : Fin 3)
    (V : Set (CylOrientedFace (auxiliaryPeriodMap (interfaceMatchingSectorOf n a b hn M))))
    (V' : Set (CylOrientedFace (auxiliaryPeriodMap (interfaceMatchingSectorOf n a b hn N))))
    (copy : AuxiliaryLiftFirstRetainedSlotCopy
      (auxiliaryPeriodMap (interfaceMatchingSectorOf n a b hn M))
      (auxiliaryPeriodMap (interfaceMatchingSectorOf n a b hn N)) i V V') :
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    let G := auxiliaryPeriodMap S
    let G' := auxiliaryPeriodMap S'
    ∃ E : AuxiliaryLiftFirstOccupiedSlots G i V ≃ AuxiliaryLiftFirstOccupiedSlots G' i V',
      ∀ k, auxiliaryLiftFirstSlotTiles S i V k.val =
        auxiliaryLiftFirstSlotTiles S' i V' (E k).val := by
  intro S S' G G'
  obtain ⟨F, F', rfl, rfl, E, hE⟩ := copy
  let e := Set.equivOfEq (occupiedSlots_eq_range G i F)
  let e' := Set.equivOfEq (occupiedSlots_eq_range G' i F')
  refine ⟨e.trans (E.trans e'.symm), fun k => ?_⟩
  exact (slotTiles_eq_image_of_lift S i F k.val).trans
    ((congrArg (Set.image (projectPeriodicTile n a b)) (hE (e k))).trans
      (slotTiles_eq_image_of_lift S' i F' (e'.symm (E (e k))).val).symm)

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- Each of the three actual owner families in the copied history has
equivalent occupied slots with exact torus tile sets (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirst_historyCopy_retainedTileSlots
    (P : TorusPartialMatching L) (hP : ((quotientHoneycomb L).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn S.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : HoneycombTorusMatching L)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive S)
    (h₃N : AuxiliarySectorVerticalActive
      (interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N))
    (height : ℤ) :
    let S' := interfaceMatchingSectorOf S.n S.Θ₁ S.Θ₂ S.localEmbedding N
    let G' := auxiliaryPeriodMap S'
    let a := height - matchingHeight S.planeMatching root.val.1
    let b := height - matchingHeight S'.planeMatching root.val.1
    let W := P.liftComponent root
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W (a, a, a) (b, b, b) (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      let agrees (i : Fin 3) (d : AuxiliaryLiftFirstRawOwner X) (d' : AuxiliaryLiftFirstRawOwner Y) :=
        let V := auxiliaryLiftFirstRetainedOwnerFaces X d
        let V' := auxiliaryLiftFirstRetainedOwnerFaces Y d'
        ∃ E : AuxiliaryLiftFirstOccupiedSlots G i V ≃ AuxiliaryLiftFirstOccupiedSlots G' i V',
          ∀ k, auxiliaryLiftFirstSlotTiles S i V k.val =
            auxiliaryLiftFirstSlotTiles S' i V' (E k).val
      ∃ (e₀ : CylHistoryOuterDefect X.history.lower ≃ CylHistoryOuterDefect Y.history.lower)
        (e₁ : CylHistoryInnerDefect X.history.lower ≃ CylHistoryInnerDefect Y.history.lower)
        (e₂ : ↥X.history.verticalDefects ≃ ↥Y.history.verticalDefects),
        (∀ d, agrees 0 (.inl (.inl d)) (.inl (.inl (e₀ d)))) ∧
        (∀ d, agrees 1 (.inl (.inr d)) (.inl (.inr (e₁ d)))) ∧
        (∀ d, agrees 2 (.inr d) (.inr (e₂ d))) := by
  intro S' G' a b W
  obtain ⟨Y, hY, e₀, e₁, e₂, h₀, h₁, h₂⟩ :=
    auxiliaryLiftFirst_historyCopy_retainedSlots X P hP root hM hW N hN h₃M h₃N height
  exact ⟨Y, hY, e₀, e₁, e₂,
    fun d => liftFirst_retainedSlots_tileEquiv S.localEmbedding S.matching N 0 _ _ (h₀ d),
    fun d => liftFirst_retainedSlots_tileEquiv S.localEmbedding S.matching N 1 _ _ (h₁ d),
    fun d => liftFirst_retainedSlots_tileEquiv S.localEmbedding S.matching N 2 _ _ (h₂ d)⟩

end TiltedIsing.Impl.RG
