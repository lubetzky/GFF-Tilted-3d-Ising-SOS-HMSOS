-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryNormalized
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstFootprintTranslation
import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionLiftRegrouping

/-! # Translation of the revised expanded orbit groups -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- Spatial translation on oriented face orbits, using equality of the period maps. -/
def auxiliaryLiftFirst_cylFaceTranslation {Λ : Type} [AddCommGroup Λ] {P Q : Λ →+ Cube}
    (hp : P = Q) (u : Cube) : CylOrientedFace P ≃ CylOrientedFace Q := by
  subst Q
  exact ((Equiv.addRight (QuotientAddGroup.mk u)).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)

@[simp] theorem auxiliaryLiftFirst_cylFaceTranslation_mk
    {Λ : Type} [AddCommGroup Λ] {P Q : Λ →+ Cube} (hp : P = Q) (u : Cube)
    (q : OrientedReferenceFace) :
    auxiliaryLiftFirst_cylFaceTranslation hp u (cylOrientedFace P q) =
      cylOrientedFace Q (orientedFaceShift u q) := by
  subst Q
  obtain ⟨⟨c, j⟩, b⟩ := q
  change (((QuotientAddGroup.mk c + QuotientAddGroup.mk u : Cube ⧸ P.range), j), b) =
    (((QuotientAddGroup.mk (c + u) : Cube ⧸ P.range), j), b)
  rw [QuotientAddGroup.mk_add]

section Sector

variable {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
variable {M N : HoneycombTorusMatching (diagonalLattice n a b)}
local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "S₁" => interfaceMatchingSectorOf n a b hn N

/-- The translated expanded groups are exactly the images of the source expanded groups. -/
theorem auxiliaryLiftFirstExpandedComponents_translate_of_footprints
    (X : AuxiliaryInterfaceHistory S₀) (Y : AuxiliaryInterfaceHistory S₁)
    (G : AuxiliaryLiftFirstBaseComponent X ≃ AuxiliaryLiftFirstBaseComponent Y)
    (hp : auxiliaryPeriodMap S₀ = auxiliaryPeriodMap S₁) (u : Cube)
    (hG : ∀ C, cylLiftFirstInterfaceExpandedFootprint Y.history (G C) =
      orientedFaceShift u '' cylLiftFirstInterfaceExpandedFootprint X.history C) :
    (∀ C, auxiliaryLiftFirstExpandedFootprint Y (G C) =
      (auxiliaryLiftFirstExpandedFootprint X C).map
        (auxiliaryLiftFirst_cylFaceTranslation hp u).toEmbedding) ∧
    auxiliaryLiftFirstExpandedComponents Y =
      (auxiliaryLiftFirstExpandedComponents X).map (Finset.mapEmbedding G.toEmbedding).toEmbedding := by
  let f : CylOrientedFace (auxiliaryPeriodMap S₀) ≃ CylOrientedFace (auxiliaryPeriodMap S₁) :=
    auxiliaryLiftFirst_cylFaceTranslation hp u
  have map (C : AuxiliaryLiftFirstBaseComponent X) :
      auxiliaryLiftFirstExpandedFootprint Y (G C) =
        (auxiliaryLiftFirstExpandedFootprint X C).map f.toEmbedding := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      have h : z ∈ cylOrientedFace (auxiliaryPeriodMap S₁) ''
          cylLiftFirstInterfaceExpandedFootprint Y.history (G C) :=
        (Set.Finite.mem_toFinset _).mp hz
      rw [hG] at h
      obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := h
      apply Finset.mem_map.mpr
      exact ⟨cylOrientedFace _ q, (Set.Finite.mem_toFinset _).mpr ⟨q, hq, rfl⟩,
        auxiliaryLiftFirst_cylFaceTranslation_mk hp u q⟩
    · intro hz
      obtain ⟨q', hq', rfl⟩ := Finset.mem_map.mp hz
      have h : q' ∈ cylOrientedFace (auxiliaryPeriodMap S₀) ''
          cylLiftFirstInterfaceExpandedFootprint X.history C :=
        (Set.Finite.mem_toFinset _).mp hq'
      obtain ⟨q, hq, rfl⟩ := h
      apply (Set.Finite.mem_toFinset _).mpr
      rw [hG]
      exact ⟨orientedFaceShift u q, ⟨q, hq, rfl⟩,
        (auxiliaryLiftFirst_cylFaceTranslation_mk hp u q).symm⟩
  refine ⟨map, ?_⟩
  have univ_map : (Finset.univ : Finset (AuxiliaryLiftFirstBaseComponent X)).map G.toEmbedding =
      (Finset.univ : Finset (AuxiliaryLiftFirstBaseComponent Y)) := by
    ext C
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.toEmbedding_apply, iff_true]
    exact G.surjective C
  unfold auxiliaryLiftFirstExpandedComponents
  rw [← univ_map]
  apply interfacePerturbedMixedComponents_map_of_overlap
  intro C _ D _
  change Disjoint (auxiliaryLiftFirstExpandedFootprint Y (G C))
      (auxiliaryLiftFirstExpandedFootprint Y (G D)) ↔ _
  rw [map C, map D]
  exact Finset.disjoint_map f.toEmbedding

end Sector

end
end TiltedIsing.Impl.Interface
