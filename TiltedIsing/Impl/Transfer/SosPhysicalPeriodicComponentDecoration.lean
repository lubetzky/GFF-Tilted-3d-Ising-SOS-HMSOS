-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalSelectedComponentIsolation
public import TiltedIsing.Impl.Sos.ConditionalLocalityGasCarrier

/-! # The complete decorations of the actual periodic SOS history -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local instance sosPeriodicDecorationTileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _
local instance sosPeriodicDecorationAtomEq {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1} :
    DecidableEq (SosEnlargedBaseAtom φ hφ) := Classical.decEq _

variable {n a b : ℕ+} {β : ℝ}
  {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
  (B : SosEnlargedCoefficientScales n a b β) (h : twoStepHistory n a b φ hφ)

/-- The actual retained history of an enlarged periodic component,
with the stage configurations recomputed over the original reference. -/
def sosPeriodicComponentDecoration (A : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
    SosOverlapComponent B φ hφ :=
  ⟨sosReconstructionPattern B h A,
    ⟨sosSelectedTwoStepHistory h (fun C => C ∈ A.supp),
      sosColumnCarrier_selectedEnlargedSummandIncluded B h A⟩⟩

private def componentBlock (A : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
    Finset (SosEnlargedBaseAtom φ hφ) :=
  EnlargedGas.mixedComponent (sosBaseAtomPattern B) (sosHistory_baseAtomEquiv h).1
    ((sosHistory_baseAtomGraphIso B h).connectedComponentEquiv A)

private theorem mem_componentBlock (A : (sosEnlargedOverlapGraph B h).ConnectedComponent)
    (d : SosEnlargedBaseAtom φ hφ) :
    d ∈ componentBlock B h A ↔
      ∃ C ∈ A.supp, sosEnlargedComponentAtom h C = d := by
  let G := sosHistory_baseAtomGraphIso B h
  rw [componentBlock, EnlargedGas.mem_mixedComponent]
  constructor
  · rintro ⟨hd, hD⟩
    obtain ⟨C, he⟩ := G.toEquiv.surjective ⟨d,hd⟩
    refine ⟨C, ?_, congrArg Subtype.val he⟩
    rw [(A.mem_supp_iff C)]
    apply (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp (φ := G)).mp
    change _ = G.connectedComponentEquiv A
    change G C = ⟨d,hd⟩ at he
    rwa [he]
  · rintro ⟨C, hC, rfl⟩
    refine ⟨(G C).property, ?_⟩
    exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp (φ := G)).mpr
      ((A.mem_supp_iff C).mp hC)

private theorem componentBlock_pattern (A : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
    EnlargedGas.mixedFamilyPattern (sosBaseAtomPattern B) (componentBlock B h A) =
      sosReconstructionPattern B h A := by
  ext t
  simp only [EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion,
    sosReconstructionPattern, Set.Finite.mem_toFinset, sosEnlargedComponentUnion,
    Set.mem_iUnion, Finset.mem_coe, mem_componentBlock]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, ht⟩
    rw [sosEnlargedComponentAtom_pattern] at ht
    exact ⟨C, hC, ht⟩
  · rintro ⟨C, hC, ht⟩
    exact ⟨sosEnlargedComponentAtom h C, ⟨C, hC, rfl⟩,
      (sosEnlargedComponentAtom_pattern B h C).symm ▸ ht⟩

private theorem componentBlock_atoms (A : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
    (sosHistory_baseAtomEquiv (sosPeriodicComponentDecoration B h A).2.1).1 =
      componentBlock B h A := by
  let keep := fun C => C ∈ A.supp
  let h' := sosSelectedTwoStepHistory h keep
  let e := sosColumnCarrier_selectedBaseComponentEquiv h keep
  ext d
  change d ∈ (sosHistory_baseAtomEquiv h').1 ↔ d ∈ componentBlock B h A
  rw [sosHistory_baseAtomEquiv_mem, mem_componentBlock]
  have he (C : {C : (historyOverlapGraph h).ConnectedComponent // keep C}) :
      sosEnlargedComponentAtom h' (e C) = sosEnlargedComponentAtom h C.1 :=
    Subtype.ext (sosSelectedHistory_componentHistory_eq h keep C)
  constructor
  · rintro ⟨D, rfl⟩
    obtain ⟨C, rfl⟩ := e.surjective D
    exact ⟨C.1,C.2,(he C).symm⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨e ⟨C,hC⟩, he ⟨C,hC⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The gas decorations on an actual history are exactly the selected
complete enlarged components used by the physical column readout. -/
theorem sosHistory_overlapGasEquiv_mem_periodicComponent
    (d : SosOverlapComponent B φ hφ) :
    d ∈ (sosHistory_overlapGasEquiv B φ hφ h).val ↔
      ∃ A : (sosEnlargedOverlapGraph B h).ConnectedComponent,
        sosPeriodicComponentDecoration B h A = d := by
  let base := sosBaseAtomFootprint (φ := φ) (hφ := hφ)
  let Q := sosBaseAtomPattern (φ := φ) (hφ := hφ) B
  let x := sosHistoryEnlargedEquiv B h
  let X : SosPeriodicDecoratedCollection B φ hφ :=
    ⟨x.1, fun P => (sosPeriodicContributingHistory_atomEquiv B P.1).symm (x.2 P)⟩
  have hx : EnlargedGas.patternDecorationBlocks base Q x =
      EnlargedGas.mixedComponents Q (sosHistory_baseAtomEquiv h).1 :=
    (sosMixedEnvelopes_enlargedExpansion_node (φ := φ) (hφ := hφ) B).2.1 h
  have hx' (A : (sosEnlargedOverlapGraph B h).ConnectedComponent) :
      componentBlock B h A ∈ EnlargedGas.patternDecorationBlocks base Q x := by
    rw [hx, EnlargedGas.mem_mixedComponents]
    exact ⟨(sosHistory_baseAtomGraphIso B h).connectedComponentEquiv A, rfl⟩
  have hdec (P : ↥x.1.val) (A : (sosEnlargedOverlapGraph B h).ConnectedComponent)
      (hblock : (x.2 P).val = componentBlock B h A) :
      (⟨P.1, X.2 P⟩ : SosOverlapComponent B φ hφ) = sosPeriodicComponentDecoration B h A := by
    have hP : P.1 = sosReconstructionPattern B h A := by
      rw [← EnlargedGas.patternDecoration_familyPattern base Q x P, hblock]
      exact componentBlock_pattern B h A
    have hh : (X.2 P).1 = (sosPeriodicComponentDecoration B h A).2.1 := by
      apply (sosHistory_baseAtomEquiv (φ := φ) (hφ := hφ)).injective
      apply Subtype.ext
      rw [componentBlock_atoms]
      have he := congrArg Subtype.val
        ((sosPeriodicContributingHistory_atomEquiv B P.1).apply_symm_apply (x.2 P))
      change (sosHistory_baseAtomEquiv (X.2 P).1).1 = (x.2 P).val at he
      exact he.trans hblock
    apply Sigma.ext hP
    apply (Subtype.heq_iff_coe_eq ?_).mpr hh
    intro k
    change sosEnlargedSummandIncluded B k P.1 ↔
      sosEnlargedSummandIncluded B k (sosReconstructionPattern B h A)
    rw [hP]
  change d ∈ (decoratedOverlapFamily (SosOverlapComponentAt B φ hφ) X).val ↔ _
  simp only [decoratedOverlapFamily, Finset.mem_map, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨P, rfl⟩
    have hm : (x.2 P).val ∈ EnlargedGas.patternDecorationBlocks base Q x :=
      (EnlargedGas.mem_patternDecorationBlocks base Q x _).mpr ⟨P,rfl⟩
    rw [hx, EnlargedGas.mem_mixedComponents] at hm
    obtain ⟨C,hC⟩ := hm
    obtain ⟨A,rfl⟩ := (sosHistory_baseAtomGraphIso B h).connectedComponentEquiv.surjective C
    exact ⟨A,(hdec P A hC.symm).symm⟩
  · rintro ⟨A, rfl⟩
    obtain ⟨P, hP⟩ := (EnlargedGas.mem_patternDecorationBlocks base Q x _).mp (hx' A)
    exact ⟨P,hdec P A hP⟩

end
end TiltedIsing.Impl.Transfer
end
