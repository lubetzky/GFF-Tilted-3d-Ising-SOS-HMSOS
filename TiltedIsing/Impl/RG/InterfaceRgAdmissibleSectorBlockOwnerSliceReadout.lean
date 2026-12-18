-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOldFaceLift
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer

/-! # Recovering the actual owner slices from a connected lift -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Ising
open scoped Classical

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Λ" => diagonalLattice (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)

/-- A physical period preserves orientation and reference face membership. -/
theorem orientedFace_shift_mem {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {σ : Cube → Bool} (hp : CylPeriodic G σ) (l : L) (f : OrientedReferenceFace)
    (hf : f ∈ orientedReferenceFaces σ) :
    (interfaceTranslateBond (G l) f.1, f.2) ∈ orientedReferenceFaces σ := by
  rcases f with ⟨⟨c, j⟩, tag⟩
  change σ c ≠ σ (c + TiltedIsing.unitVec j) ∧ σ c = tag at hf
  change σ (c + G l) ≠ σ (c + G l + TiltedIsing.unitVec j) ∧ σ (c + G l) = tag
  rw [add_right_comm c, hp, hp]
  exact hf

/-- A physical period preserves the complete footprint of a cylindrical owner. -/
theorem axisFootprint_shift_mem {L : Type} [AddCommGroup L] {G : L →+ Cube}
    (i : Fin 3) {σ : Cube → Bool} (hp : CylPeriodic G σ) (l : L)
    (D : Set (CylAxisSquareTorus G i)) (f : OrientedReferenceFace)
    (hf : f ∈ axisReferenceFootprint i σ (nbhd2 (cylAxisSupportLift G i D))) :
    (interfaceTranslateBond (G l) f.1, f.2) ∈
      axisReferenceFootprint i σ (nbhd2 (cylAxisSupportLift G i D)) := by
  have mask (c : Cube) (hc : axisPlanePoint i c ∈ nbhd2 (cylAxisSupportLift G i D)) :
      axisPlanePoint i (c + G l) ∈ nbhd2 (cylAxisSupportLift G i D) := by
    obtain ⟨w, hw, hc⟩ := mem_nbhd2_exists hc
    have hs : w + axisProjection i (G l) ∈ cylAxisSupportLift G i D := by
      change (QuotientAddGroup.mk (w + axisProjection i (G l)) : CylAxisSquareTorus G i) ∈ D
      change (QuotientAddGroup.mk w : CylAxisSquareTorus G i) ∈ D at hw
      have he : (QuotientAddGroup.mk (w + axisProjection i (G l)) : CylAxisSquareTorus G i) =
          QuotientAddGroup.mk w :=
        QuotientAddGroup.eq_iff_sub_mem.mpr ⟨l, by rw [add_sub_cancel_left]; rfl⟩
      rwa [he]
    apply mem_nbhd2_of_sqStarDist_le hs
    change sqStarDist (axisProjection i (c + G l)) (w + axisProjection i (G l)) ≤ 2
    rw [map_add, sqStarDist_eq_supDist]
    change sqStarDist (axisProjection i c) w ≤ 2 at hc
    rw [sqStarDist_eq_supDist] at hc
    simpa [Prod.add_def] using hc
  exact ⟨orientedFace_shift_mem hp l f hf.1, mask _ hf.2.1, by
    change axisPlanePoint i (f.1.1 + G l + TiltedIsing.unitVec f.1.2) ∈ _
    rw [add_right_comm f.1.1]
    exact mask _ hf.2.2⟩

/-- The oriented faces kept by the original owner, before taking cylinder
orbits (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
def auxiliaryOldOwnerFootprint {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : AuxiliaryOldOwner X) :
    Set OrientedReferenceFace :=
  d.elim
    (fun l => l.elim (cylHistoryOuterFootprint X.history.lower) (fun a =>
      cylHistoryInnerFootprint X.history.lower a ∩ orientedReferenceFaces (auxiliaryReference S)))
    (fun a => cylInterfaceBaseAssignedFootprint X.history.lower X.history.verticalDefects (.inr a))

theorem auxiliaryOldOwnerFootprint_reference {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : AuxiliaryOldOwner X) :
    auxiliaryOldOwnerFootprint X d ⊆ orientedReferenceFaces (auxiliaryReference S) := by
  intro f hf
  rcases d with (a | a) | a
  · exact hf.1
  · exact hf.2
  · exact hf.1

private theorem auxiliaryOldOwnerFootprint_shift {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (d : AuxiliaryOldOwner X)
    (l : diagonalLattice S.n S.Θ₁ S.Θ₂) (f : OrientedReferenceFace)
    (hf : f ∈ auxiliaryOldOwnerFootprint X d) :
    (interfaceTranslateBond (auxiliaryPeriodMap S l) f.1, f.2) ∈
      auxiliaryOldOwnerFootprint X d := by
  rcases d with (a | a) | a
  · exact axisFootprint_shift_mem 0 (auxiliaryReference_periodic S) l a.val.support f hf
  · exact ⟨axisFootprint_shift_mem 1 X.history.lower.intermediatePeriodic.1 l a.val.support f hf.1,
      orientedFace_shift_mem (auxiliaryReference_periodic S) l f hf.2⟩
  · exact axisFootprint_shift_mem 2 (auxiliaryReference_periodic S) l a.val.support f hf

/-- Every orbit of an actual original-owner slot has a representative
in the complete owner footprint on the selected connected lift. This
also holds for orbits of walls crossing a period cut
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryNormalizedBlock_ownerSlot_readout
    (B : AuxiliaryNormalizedBlock S₀) (P : TorusPartialMatching Λ)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
    (hW : auxiliaryContactWindowTriangleSupport U s (auxiliaryNormalizedBlockFootprint U s B) ⊆
      P.support)
    (d : AuxiliaryOldOwner B.val) (j : AuxiliaryOldOwnerSlot B.val d) :
    cylOrientedFace (auxiliaryPeriodMap S₀) ''
      {f ∈ auxiliaryOldOwnerFootprint B.val d |
        IsWBond (P.liftComponent root) f.1 ∧
          auxiliaryOldOwnerSlot B.val d (cylOrientedFace (auxiliaryPeriodMap S₀) f) = j} =
      {q ∈ auxiliaryOldOwnerFaces B.val d | auxiliaryOldOwnerSlot B.val d q = j} := by
  let G := auxiliaryPeriodMap S₀
  let F := auxiliaryOldOwnerFootprint B.val d
  ext q
  constructor
  · rintro ⟨f, ⟨hf, _, hj⟩, rfl⟩
    exact ⟨⟨f, hf, rfl⟩, hj⟩
  · rintro ⟨hq, hj⟩
    obtain ⟨f, hf, hqf⟩ : q ∈ cylOrientedFace G '' F := hq
    obtain ⟨l, horbit, hlift⟩ :=
      auxiliaryNormalizedBlock_oldFace_lifts U s B P hP root hW d f
        (auxiliaryOldOwnerFootprint_reference B.val d hf) ⟨f, hf, rfl⟩
    refine ⟨_, ⟨auxiliaryOldOwnerFootprint_shift B.val d l f hf, hlift, ?_⟩, horbit.trans hqf⟩
    exact (congrArg (auxiliaryOldOwnerSlot B.val d) (horbit.trans hqf)).trans hj

end TiltedIsing.Impl.RG
