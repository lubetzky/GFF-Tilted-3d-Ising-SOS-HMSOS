-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLongSlots
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryConfigCopy
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockVerticalStage

/-! # Retained owners of the same copied history used by the marked gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Two histories have paired owners in their respective sorting directions,
with exact torus tiles in each occupied slot. -/
def AuxiliaryLiftFirstOwnerTilesAgree {M N : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory M) (Y : AuxiliaryInterfaceHistory N)
    (p : PeriodicTile M.n M.Θ₁ M.Θ₂ ↪ PeriodicTile N.n N.Θ₁ N.Θ₂) : Prop :=
  ∃ e : AuxiliaryLiftFirstRawOwner X ≃ AuxiliaryLiftFirstRawOwner Y,
    ∀ d,
      let axis : ∀ {S : InterfaceMatchingSector} {Z : AuxiliaryInterfaceHistory S},
          AuxiliaryLiftFirstRawOwner Z → Fin 3 :=
        fun d => d.elim (fun l => l.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2)
      let i := axis d
      let V := auxiliaryLiftFirstRetainedOwnerFaces X d
      let V' := auxiliaryLiftFirstRetainedOwnerFaces Y (e d)
      axis (e d) = i ∧
        ∃ E : AuxiliaryLiftFirstOccupiedSlots (auxiliaryPeriodMap M) i V ≃
              AuxiliaryLiftFirstOccupiedSlots (auxiliaryPeriodMap N) i V',
          ∀ k, p '' auxiliaryLiftFirstSlotTiles M i V k.val =
            auxiliaryLiftFirstSlotTiles N i V' (E k).val

/-- Transport the owner-slot readout along an equality of sector indices. -/
theorem auxiliaryLiftFirst_ownerTilesAgree_cast {M N N' : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory M) (Y : AuxiliaryInterfaceHistory N)
    (h : N = N') (p : PeriodicTile M.n M.Θ₁ M.Θ₂ ↪ PeriodicTile N.n N.Θ₁ N.Θ₂)
    (agree : AuxiliaryLiftFirstOwnerTilesAgree X Y p) :
    AuxiliaryLiftFirstOwnerTilesAgree X (Equiv.cast (congrArg AuxiliaryInterfaceHistory h) Y)
      (p.trans ((Equiv.cast (congrArg (fun S : InterfaceMatchingSector =>
        PeriodicTile S.n S.Θ₁ S.Θ₂) h)).toEmbedding)) := by
  subst N'
  exact agree

variable {M : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory M)
local notation "Λ" => diagonalLattice M.n M.Θ₁ M.Θ₂

-- Statement (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). The connected containing partial
-- matching and one anchored face specify the period-map copy. The hypothesis
-- is its actual changed-spin trace. The conclusion records the exact owner
-- slot tile readout of that very copy, including winding slots.
/-- The history in any copy with the prescribed anchored changed-spin trace
has exactly the same retained owner-slot tile readout. -/
theorem auxiliaryLiftFirst_ownerTilesAgree_of_historyTrace
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root : P.liftSupport) (hM : P.ContainedIn M.planeMatching)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (N : HoneycombTorusMatching Λ)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv M.n M.Θ₁ M.Θ₂ M.localEmbedding N))
    (h₃M : AuxiliarySectorVerticalActive M)
    (h₃N : AuxiliarySectorVerticalActive (interfaceMatchingSectorOf M.n M.Θ₁ M.Θ₂ M.localEmbedding N))
    (height : ℤ)
    (Y : AuxiliaryInterfaceHistory (interfaceMatchingSectorOf M.n M.Θ₁ M.Θ₂ M.localEmbedding N)) :
    let N₀ := interfaceMatchingSectorOf M.n M.Θ₁ M.Θ₂ M.localEmbedding N
    let a := height - matchingHeight M.planeMatching root.val.1
    let b := height - matchingHeight N₀.planeMatching root.val.1
    AuxiliaryStageCopySupport N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
      (auxiliaryReference M) X.history.interface Y.history.interface →
    AuxiliaryLiftFirstOwnerTilesAgree X Y (Function.Embedding.refl _) := by
  intro N₀ a b trace
  obtain ⟨Z, hZ, e₀, e₁, e₂, h₀, h₁, h₂⟩ :=
    auxiliaryLiftFirst_historyCopy_retainedTileSlots X P hP root hM hW N hN h₃M h₃N height
  have he : Z = Y := auxiliaryHistory_interface_injective N₀
    (auxiliaryStageCopy_eq_of_support N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
      (auxiliaryReference M) X.history.interface Z.history.interface Y.history.interface hZ trace)
  subst Z
  refine ⟨(e₀.sumCongr e₁).sumCongr e₂, fun d => ?_⟩
  rcases d with (d | d) | d
  · obtain ⟨E, hE⟩ := h₀ d
    exact ⟨rfl, E, fun k => (Set.image_id _).trans (hE k)⟩
  · obtain ⟨E, hE⟩ := h₁ d
    exact ⟨rfl, E, fun k => (Set.image_id _).trans (hE k)⟩
  · obtain ⟨E, hE⟩ := h₂ d
    exact ⟨rfl, E, fun k => (Set.image_id _).trans (hE k)⟩

end
end TiltedIsing.Impl.RG
