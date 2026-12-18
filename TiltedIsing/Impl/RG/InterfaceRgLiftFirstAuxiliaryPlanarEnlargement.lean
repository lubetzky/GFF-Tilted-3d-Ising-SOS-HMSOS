-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarSlotCarrier
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarTube
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # The intrinsic planar retained-row enlargement -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris TiltedIsing.Impl.Ising
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀)
variable {φ : PlanarFootprintReference} (T : Finset (HexVertex × HexVertex))
variable (t : ℝ) (g : (auxiliaryLiftFirstPlanarWindowGas U φ T t).Config) (L : ℕ)

/-- The exact planar tiles of a retained occurrence in the marked gas. -/
def auxiliaryLiftFirstPlanarSlotTiles (j : AuxiliaryLiftFirstPlanarLongSlots U T t g L) :
    Set (HexVertex × HexVertex) :=
  (fun f : OrientedReferenceFace => plaquetteEdge f.1.1 f.1.2) ''
    auxiliaryLiftFirstPlanarRetainedSlot j.1.val.val.val j.2.1 j.2.2.val

/-- Low-cost enlargement on the planar tiling, using the centers of every
retained row occurrence and the remainder of the actual raw group.
Containment is tested on the entire enlargement. -/
def auxiliaryLiftFirstPlanarRetainedEnlargement (R : ℝ) : Set (HexVertex × HexVertex) :=
  (⋃ j : AuxiliaryLiftFirstPlanarLongSlots U T t g L,
    tilingClosure φ.tiling (triangularBallUnion (lozengeCenter ''
      auxiliaryLiftFirstPlanarSlotTiles U T t g L j) R)) ∪
    (((auxiliaryLiftFirstPlanarWindowGas U φ T t).pattern g : Set _) \
      (⋃ j : AuxiliaryLiftFirstPlanarLongSlots U T t g L,
        auxiliaryLiftFirstPlanarSlotTiles U T t g L j))

private theorem planarRetainedFace_in_expanded
    (H : InterfaceFinitePlanarHistory φ) (d : AuxiliaryLiftFirstPlanarOwner H)
    (f : OrientedReferenceFace) (hf : f ∈ auxiliaryLiftFirstPlanarRetainedOwnerFaces H d) :
    ∃ C, f ∈ auxiliaryLiftFirstPlanarExpandedComponent H C := by
  have assigned : ∃ B : H.BaseObject, f ∈ H.assignedFootprint B ∧ f ∈ orientedReferenceFaces φ.spin := by
    rcases d with (x | x) | x
    · exact ⟨.inl (H.lower.overlapGraph.connectedComponentMk (.inl x)),
        Set.mem_iUnion₂.mpr ⟨.inl x, rfl, hf⟩, hf.1⟩
    · refine ⟨.inl (H.lower.overlapGraph.connectedComponentMk (.inr x)), ?_, hf.2⟩
      apply Set.mem_iUnion₂.mpr
      refine ⟨.inr x, rfl, Set.mem_iUnion₂.mpr ⟨f, hf.1, Or.inl ⟨rfl, ?_⟩⟩⟩
      exact ⟨hf.1.1, hf.2⟩
    · exact ⟨.inr x, hf, hf.1⟩
  obtain ⟨B, hfB, hφ⟩ := assigned
  let C := H.overlapGraph.connectedComponentMk B
  have hfC : f ∈ H.componentFootprint C := Set.mem_iUnion₂.mpr ⟨B, rfl, hfB⟩
  let v := (plaquetteEdge f.1.1 f.1.2).1
  have hv : v ∈ projectedPlaquetteTriangles f.1 :=
    (mem_projectedPlaquetteTriangles_iff _ _).mpr (Or.inl rfl)
  exact ⟨C, hφ, v, hv, Or.inl ⟨f, hfC, (mem_projectedPlaquetteTriangles_iff _ _).mp hv⟩⟩

/-- Every retained tile belongs to the raw pattern of its concrete planar
configuration. In particular the remainder removes only actual raw tiles. -/
theorem auxiliaryLiftFirst_planarSlotTiles_subset_pattern
    (hT : (T : Set _) ⊆ φ.tiling) (j : AuxiliaryLiftFirstPlanarLongSlots U T t g L) :
    auxiliaryLiftFirstPlanarSlotTiles U T t g L j ⊆
      ((auxiliaryLiftFirstPlanarWindowGas U φ T t).pattern g : Set _) := by
  rintro e ⟨f, hf, rfl⟩
  let B := j.1.val
  obtain ⟨C, hC⟩ := planarRetainedFace_in_expanded B.val.val j.2.1 f hf.1
  let e := plaquetteEdge f.1.1 f.1.2
  have hv : e.1 ∈ triangleSupport T := B.property C
    ⟨f, hC, Or.inl rfl⟩
  obtain ⟨q, hq, h₁⟩ := (mem_triangleSupport_iff T e.1).mp hv
  have heφ : e ∈ φ.tiling := by
    change e ∈ surfacePlaquetteImage φ.spin
    have hp := (orientedReferenceFace_positive_of_monotone _
      (isMonotoneSurface_of_monotone3 φ.monotone) f hC.1).2
    exact ⟨⟨f.1, hp⟩, rfl⟩
  obtain ⟨u, _, hu⟩ := φ.isPerfectMatching.2 e.1
  have hu' : e = q := (hu e ⟨heφ, Or.inl rfl⟩).trans (hu q ⟨hT hq, h₁⟩).symm
  change e ∈ (auxiliaryLiftFirstPlanarWindowGas U φ T t).pattern g
  simp only [GasData.pattern, Finset.mem_biUnion]
  refine ⟨.inl B, Finset.mem_preimage.mp j.1.property, ?_⟩
  exact Finset.mem_filter.mpr ⟨hu'.symm ▸ hq, C, f, hC, rfl⟩

-- Statement (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- Matching each actual owner slot to its complete straight row gives
-- the same full tube union and the same uncovered raw tiles.
theorem auxiliaryLiftFirst_planarRetainedEnlargement_eq_stack
    {I : Type} [Fintype I] (e : I ≃ AuxiliaryLiftFirstPlanarLongSlots U T t g L)
    (J : I → StraightRow) (R : ℝ)
    (hJ : ∀ j, (L : ℝ) ≤ (J j).length)
    (read : ∀ j, ((J j).tiles : Set _) = auxiliaryLiftFirstPlanarSlotTiles U T t g L (e j)) :
    auxiliaryLiftFirstPlanarRetainedEnlargement U T t g L R =
      stackEnlargement φ.tiling ((auxiliaryLiftFirstPlanarWindowGas U φ T t).pattern g)
        (fun j => .inr (J j)) L R := by
  let pieces : I → StackCoverPiece := fun i => .inr (J i)
  have hret : retainedRows pieces L = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => hJ i)
  have hrow (j : ↥(retainedRows pieces L)) : retainedRow pieces L j = J j.val :=
    (Sum.inr.inj (retainedRow_piece pieces L j)).symm
  let F (j : AuxiliaryLiftFirstPlanarLongSlots U T t g L) :=
    auxiliaryLiftFirstPlanarSlotTiles U T t g L j
  let A (j : AuxiliaryLiftFirstPlanarLongSlots U T t g L) :=
    tilingClosure φ.tiling (triangularBallUnion (lozengeCenter '' F j) R)
  have tube (j : ↥(retainedRows pieces L)) :
      straightTube φ.tiling (retainedRow pieces L j) R = A (e j.val) := by
    simp only [straightTube, rowBallUnion, hrow, A, F, read]
  have tubes : (⋃ j : ↥(retainedRows pieces L), straightTube φ.tiling (retainedRow pieces L j) R) =
      ⋃ j, A j := by
    ext p
    simp only [Set.mem_iUnion, tube]
    constructor
    · rintro ⟨j, hp⟩
      exact ⟨e j.val, hp⟩
    · rintro ⟨j, hp⟩
      obtain ⟨k, rfl⟩ := e.surjective j
      exact ⟨⟨k, hret.symm ▸ Finset.mem_univ k⟩, hp⟩
  have rem : ((retainedRows pieces L).biUnion (fun i => pieceTiles (pieces i)) : Set _) =
      ⋃ j, F j := by
    ext p
    simp only [hret, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Set.mem_iUnion, pieces, pieceTiles]
    constructor
    · rintro ⟨j, hp⟩
      refine ⟨e j, ?_⟩
      change p ∈ auxiliaryLiftFirstPlanarSlotTiles U T t g L (e j)
      rw [← read j]
      exact hp
    · rintro ⟨j, hp⟩
      obtain ⟨k, rfl⟩ := e.surjective j
      refine ⟨k, ?_⟩
      change p ∈ auxiliaryLiftFirstPlanarSlotTiles U T t g L (e k) at hp
      rw [← read k] at hp
      exact hp
  change (⋃ j, A j) ∪ (_ \ ⋃ j, F j) = stackEnlargement _ _ pieces L R
  rw [stackEnlargement, tubes, rowRemainder, Finset.coe_sdiff, rem]

end
end TiltedIsing.Impl.RG
