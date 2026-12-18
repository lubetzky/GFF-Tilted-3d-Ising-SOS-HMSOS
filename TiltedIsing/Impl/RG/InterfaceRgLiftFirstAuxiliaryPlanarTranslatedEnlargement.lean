-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarDiagonalObjects
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPatchRawGroups
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarEnvelopes
import TiltedIsing.Impl.Lozenge.GeometryLatticeTubes
import TiltedIsing.Impl.Lozenge.GeometryLatticeWitness
import TiltedIsing.Impl.Sos.PlanarHistoryReferenceEnlargement

/-! # Arbitrary translations of the exact lift-first planar enlargement -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem translatedBallUnion_mem (d : HexCoord) (A : Set (HexVertex × HexVertex))
    (R : ℝ) (x : DiagonalPoint) :
    x + realHex d ∈ triangularBallUnion (lozengeCenter '' (translatedEdge d '' A)) R ↔
      x ∈ triangularBallUnion (lozengeCenter '' A) R := by
  unfold triangularBallUnion
  constructor
  · rintro ⟨_, ⟨_, ⟨e, he, rfl⟩, rfl⟩, hx⟩
    rw [lozengeCenter_translate] at hx
    exact ⟨lozengeCenter e, ⟨e, he, rfl⟩, (triangularBall_translate_mem d x _ R).mp hx⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
    refine ⟨lozengeCenter (translatedEdge d e), ⟨_, ⟨e, he, rfl⟩, rfl⟩, ?_⟩
    rw [lozengeCenter_translate]
    exact (triangularBall_translate_mem d x _ R).mpr hx

private theorem translatedSlotClosure_mem (φ : PlanarFootprintReference) (v : Cube)
    (A : Set (HexVertex × HexVertex)) (R : ℝ) (e : HexVertex × HexVertex) :
    let d := -diagProj v
    translatedEdge d e ∈ tilingClosure (latticeShiftReference v φ).tiling
      (triangularBallUnion (lozengeCenter '' (translatedEdge d '' A)) R) ↔
    e ∈ tilingClosure φ.tiling (triangularBallUnion (lozengeCenter '' A) R) := by
  intro d
  rw [mem_tilingClosure_open_iff _ (planarHistory_ballUnion_isOpen _ _),
    mem_tilingClosure_open_iff _ (planarHistory_ballUnion_isOpen _ _)]
  have ht := latticeShiftReference_tiling v φ e
  rw [show translatedEdge d e ∈ (latticeShiftReference v φ).tiling ↔ e ∈ φ.tiling from ht]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨x, hxe, hx⟩
    refine ⟨x - realHex d, ?_, ?_⟩
    · exact (lozengeRegion_translate_mem d e _).mp (by simpa only [sub_add_cancel] using hxe)
    · exact (translatedBallUnion_mem d A R _).mp (by simpa only [sub_add_cancel] using hx)
  · rintro ⟨x, hxe, hx⟩
    exact ⟨x + realHex d, (lozengeRegion_translate_mem d e x).mpr hxe,
      (translatedBallUnion_mem d A R x).mpr hx⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (φ : PlanarFootprintReference)
variable (T : Finset (HexVertex × HexVertex)) (v : Cube)

local notation "ψ" => latticeShiftReference v φ
local notation "d" => -diagProj v
local notation "T₁" => translatedPattern d T
local notation "G" => auxiliaryLiftFirstPlanarWindowGas U φ T
local notation "H" => auxiliaryLiftFirstPlanarWindowGas U ψ T₁

/-- A translation of the raw pattern and all retained slot tile sets
moves the full enlargement, including all closure tiles and the remainder. -/
theorem auxiliaryLiftFirst_planarEnlargement_translate_of_slotEquiv
    (t β : ℝ) (L : ℕ) (R : ℝ) (g : (G t).Config) (h : (H t).Config)
    (pat : (H t).pattern h = translatedPattern d ((G t).pattern g))
    (hc : auxiliaryLiftFirstPlanarGasCost U ψ T₁ h = auxiliaryLiftFirstPlanarGasCost U φ T g)
    (S : AuxiliaryLiftFirstPlanarLongSlots U T t g L ≃ AuxiliaryLiftFirstPlanarLongSlots U T₁ t h L)
    (hs : ∀ j, auxiliaryLiftFirstPlanarSlotTiles U T₁ t h L (S j) =
      translatedEdge d '' auxiliaryLiftFirstPlanarSlotTiles U T t g L j)
    (e : HexVertex × HexVertex) :
    translatedEdge d e ∈ auxiliaryLiftFirstPlanarEnlargement U ψ T₁ t β L R h ↔
      e ∈ auxiliaryLiftFirstPlanarEnlargement U φ T t β L R g := by
  have hp : translatedEdge d e ∈ (H t).pattern h ↔ e ∈ (G t).pattern g := by
    rw [pat, mem_translatedPattern]
  have hc' : ((H t).pattern h).card = ((G t).pattern g).card :=
    (congrArg Finset.card pat).trans (Finset.card_map _)
  unfold auxiliaryLiftFirstPlanarEnlargement
  rw [hc', hc]
  split
  · exact hp
  unfold auxiliaryLiftFirstPlanarRetainedEnlargement
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_coe]
  have ir {A B : Type} (E : A ≃ B) (p : B → Prop) (q : A → Prop)
      (r : ∀ x, p (E x) ↔ q x) : (∃ y, p y) ↔ ∃ x, q x :=
    ⟨fun ⟨y, hy⟩ => ⟨E.symm y, (r (E.symm y)).mp (by simpa only [E.apply_symm_apply] using hy)⟩,
      fun ⟨x, hx⟩ => ⟨E x, (r x).mpr hx⟩⟩
  refine or_congr (ir S _ _ ?_) (and_congr hp (not_congr (ir S _ _ ?_)))
  · intro j
    rw [hs j]
    exact translatedSlotClosure_mem φ v _ R e
  · intro j
    rw [hs j]
    constructor
    · rintro ⟨p, hp, hpe⟩
      exact ((edgeTranslationEquiv d).injective hpe) ▸ hp
    · intro hp
      exact ⟨e, hp, rfl⟩

end
end TiltedIsing.Impl.RG
