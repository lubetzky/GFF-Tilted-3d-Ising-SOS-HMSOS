-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorWallIncidences
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorInnerIncidence
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryBlockCover
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryInnerRows

/-! # Reading original-owner incidences of auxiliary blocks in the tile carrier -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "P₀" => auxiliaryPeriodMap (U.sectorEquiv s)
local notation "Faces" => CylOrientedFace P₀
local notation "Contact" => U.family.Plaquette (some s)
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)

/-- Read a face orbit of an original owner on the common contact carrier. -/
def auxiliaryOldIncidenceContact (q : Faces) : Contact :=
  (U.auxiliaryPlaquetteEquiv s).symm (auxiliaryBondOrbitEquiv S₀ q.1)

private theorem wallNormal_ne_two (w : Fin 2) : verticalWallNormal w ≠ 2 := by
  fin_cases w <;> decide

private theorem exists_wallNormal_of_ne_two (j : Fin 3) (hj : j ≠ 2) :
    ∃ w : Fin 2, j = verticalWallNormal w := by
  fin_cases j
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact (hj rfl).elim

private theorem rotatedIncidence_image {α δ ε κ : Type*} (e : α ≃ δ)
    (V : Set α) (idx : δ → ε) (i : ε) (f : α → κ) :
    (fun q => f (e.symm q)) '' {q ∈ e '' V | idx q = i} =
      f '' {q ∈ V | idx (e q) = i} := by
  ext p
  constructor
  · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hi⟩, rfl⟩
    simpa only [Equiv.symm_apply_apply] using
      (Set.mem_image_of_mem f (show q ∈ {q ∈ V | idx (e q) = i} from ⟨hq, hi⟩))
  · rintro ⟨q, ⟨hq, hi⟩, rfl⟩
    refine ⟨e q, ⟨Set.mem_image_of_mem e hq, hi⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]

/-- Each actual original-owner slot is either at most a dot, or exactly
the contact image of an injectively projected straight row. Quotient slot
representatives may be chosen in all three frames (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_oldIncidence_dot_or_row
    (X : AuxiliaryInterfaceHistory S₀) (d : AuxiliaryOldOwner X) (i : AuxiliaryOldOwnerSlot X d) :
    let V := {q ∈ auxiliaryOldOwnerFaces X d | auxiliaryOldOwnerSlot X d q = i}
    (auxiliaryOldIncidenceContact U s '' V).Subsingleton ∨
      ∃ (J : StraightRow) (f : Fin J.length ↪ ↥Ref),
        auxiliaryOldIncidenceContact U s '' V = Set.range (fun k => (f k).val) ∧
        ∀ k, auxiliaryContactReferenceTile U s (f k) =
          projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ (J.tile k.val) := by
  intro V
  rcases d with (d | d) | d
  · change CylAxisSquareTorus (cylRot 0 P₀) 2 × Fin 3 at i
    obtain ⟨v, j⟩ := i
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
    let rot := cylRotOrbitEquiv P₀ 0
    let A := auxiliaryOldOwnerFaces X (.inl (.inl d))
    let W := {q ∈ rot '' A | cylVerticalFaceIndex q = (QuotientAddGroup.mk x, j)}
    have he : auxiliaryOldIncidenceContact U s '' V =
        (fun q => auxiliaryOldIncidenceContact U s (rot.symm q)) '' W :=
      (rotatedIncidence_image rot A cylVerticalFaceIndex _ _).symm
    rw [he]
    by_cases hj : j = 2
    · subst j
      left
      apply Set.Subsingleton.image
      obtain ⟨I, _, h⟩ := auxiliaryHistory_outerIncidence_eq_rows X d
      intro a ha b hb
      have hd (q : CylOrientedFace (cylRot 0 P₀)) (hq : q ∈ W) :=
        ((h x 2 q).mp hq).2
      rcases hd a ha with ⟨_, rfl⟩ | ⟨w, hw, _⟩
      · rcases hd b hb with ⟨_, rfl⟩ | ⟨w, hw, _⟩
        · rfl
        · exact (wallNormal_ne_two w hw.symm).elim
      · exact (wallNormal_ne_two w hw.symm).elim
    · obtain ⟨w, rfl⟩ := exists_wallNormal_of_ne_two j hj
      by_cases h : W.Nonempty
      · exact Or.inr (auxiliaryHistory_outerWallIncidence_eq_row U s X d x w h)
      · left
        rw [Set.not_nonempty_iff_eq_empty.mp h, Set.image_empty]
        exact Set.subsingleton_empty
  · change CylAxisSquareTorus (cylRot 1 P₀) 2 × Fin 3 at i
    obtain ⟨v, j⟩ := i
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
    let rot := cylRotOrbitEquiv P₀ 1
    let A := auxiliaryOldOwnerFaces X (.inl (.inr d))
    let W := {q ∈ rot '' A | cylVerticalFaceIndex q = (QuotientAddGroup.mk x, j)}
    have he : auxiliaryOldIncidenceContact U s '' V =
        (fun q => auxiliaryOldIncidenceContact U s (rot.symm q)) '' W :=
      (rotatedIncidence_image rot A cylVerticalFaceIndex _ _).symm
    rw [he]
    by_cases hj : j = 2
    · subst j
      left
      apply Set.Subsingleton.image
      have hz := auxiliaryHistory_innerRetainedDot_quotient X d x
      dsimp only at hz
      change W = _ at hz
      rw [hz]
      split_ifs
      · exact Set.subsingleton_singleton
      · exact Set.subsingleton_empty
    · obtain ⟨w, rfl⟩ := exists_wallNormal_of_ne_two j hj
      exact Or.inr (auxiliaryHistory_innerWallIncidence_eq_row U s X d x w)
  · change CylAxisSquareTorus P₀ 2 × Fin 3 at i
    obtain ⟨v, j⟩ := i
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
    by_cases hj : j = 2
    · subst j
      left
      apply Set.Subsingleton.image
      obtain ⟨I, _, h⟩ := auxiliaryHistory_verticalIncidence_eq_rows X d
      intro a ha b hb
      have hd (q : Faces) (hq : q ∈ V) := ((h x 2 q).mp hq).2
      rcases hd a ha with ⟨_, rfl⟩ | ⟨w, hw, _⟩
      · rcases hd b hb with ⟨_, rfl⟩ | ⟨w, hw, _⟩
        · rfl
        · exact (wallNormal_ne_two w hw.symm).elim
      · exact (wallNormal_ne_two w hw.symm).elim
    · obtain ⟨w, rfl⟩ := exists_wallNormal_of_ne_two j hj
      by_cases h : V.Nonempty
      · obtain ⟨f, hV, hf⟩ := auxiliaryHistory_verticalWallIncidence_eq_row U s X d x w h
        exact Or.inr ⟨_, f, hV, hf⟩
      · left
        rw [Set.not_nonempty_iff_eq_empty.mp h, Set.image_empty]
        exact Set.subsingleton_empty

end
end TiltedIsing.Impl.RG
