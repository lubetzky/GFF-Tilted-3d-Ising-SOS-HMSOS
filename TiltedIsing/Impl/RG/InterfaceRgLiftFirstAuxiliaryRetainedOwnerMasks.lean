-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRawOwnerOverlap
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockOwnerSliceReadout
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationLiftGeometry

/-! # Retained physical face orbits of the revised owners -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- Taking face orbits commutes with retaining faces of a periodic reference. -/
theorem liftFirst_cylFace_image_inter_reference {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {σ : Cube → Bool} (hσ : CylPeriodic G σ) (F : Set OrientedReferenceFace) :
    (cylOrientedFace G '' F) ∩ (cylOrientedFace G '' orientedReferenceFaces σ) =
      cylOrientedFace G '' (F ∩ orientedReferenceFaces σ) := by
  ext q
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, g, hg, he⟩
    obtain ⟨p, hp⟩ := (liftFirst_cylOrientedFace_eq_iff_exists_shift G f g).mp he.symm
    refine ⟨f, ⟨hf, ?_⟩, rfl⟩
    rw [← hp]
    exact orientedFace_shift_mem hσ p g hg
  · rintro ⟨f, ⟨hf, hs⟩, rfl⟩
    exact ⟨⟨f, hf, rfl⟩, f, hs, rfl⟩

/-- The translated spins on both incident cubes determine oriented face membership. -/
theorem liftFirst_orientedFace_mem_iff_of_copy {W : Set HexVertex}
    (σ τ : Cube → Bool) (t : Cube)
    (hcopy : ∀ c, MeetsW W c → τ (c + t) = σ c)
    (f : OrientedReferenceFace)
    (hf : ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W) :
    f ∈ orientedReferenceFaces σ ↔ orientedFaceShift t f ∈ orientedReferenceFaces τ := by
  let v := (plaquetteEdge f.1.1 f.1.2).1
  have hv : v ∈ projectedPlaquetteTriangles f.1 := (mem_projectedPlaquetteTriangles_iff _ _).mpr (Or.inl rfl)
  obtain ⟨j, hj⟩ := face_mem_hexTri f.1.1 f.1.2 v hv
  obtain ⟨k, hk⟩ := face_mem_hexTri_succ f.1.1 f.1.2 v hv
  have h₁ := hcopy f.1.1 ⟨j, hj ▸ hf v hv⟩
  have h₂ := hcopy (f.1.1 + TiltedIsing.unitVec f.1.2) ⟨k, hk ▸ hf v hv⟩
  change (σ f.1.1 ≠ σ (f.1.1 + TiltedIsing.unitVec f.1.2) ∧ σ f.1.1 = f.2) ↔
    (τ (f.1.1 + t) ≠ τ (f.1.1 + t + TiltedIsing.unitVec f.1.2) ∧ τ (f.1.1 + t) = f.2)
  rw [add_right_comm f.1.1, h₁, h₂]

private theorem rootedFaceCopy_inter_reference {L : Type} [AddCommGroup L]
    {G G' : L →+ Cube} {σ τ : Cube → Bool}
    (hσ : CylPeriodic G σ) (hτ : CylPeriodic G' τ) {W : Set HexVertex} {t : Cube}
    (hcopy : ∀ c, MeetsW W c → τ (c + t) = σ c)
    {V : Set (CylOrientedFace G)} {V' : Set (CylOrientedFace G')}
    (hV : AuxiliaryLiftFirstRootedFaceCopy G G' W t V V') :
    AuxiliaryLiftFirstRootedFaceCopy G G' W t
      (V ∩ (cylOrientedFace G '' orientedReferenceFaces σ))
      (V' ∩ (cylOrientedFace G' '' orientedReferenceFaces τ)) := by
  obtain ⟨F, hF, rfl, rfl⟩ := hV
  refine ⟨F ∩ orientedReferenceFaces σ, fun f hf => hF f hf.1, liftFirst_cylFace_image_inter_reference hσ F, ?_⟩
  rw [liftFirst_cylFace_image_inter_reference hτ]
  congr 1
  ext f
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, ht⟩
    exact ⟨g, ⟨hg, (liftFirst_orientedFace_mem_iff_of_copy σ τ t hcopy g (hF g hg)).mpr ht⟩, rfl⟩
  · rintro ⟨g, ⟨hg, hs⟩, rfl⟩
    exact ⟨⟨g, hg, rfl⟩, (liftFirst_orientedFace_mem_iff_of_copy σ τ t hcopy g (hF g hg)).mp hs⟩

/-- Rows use faces retained on the original matching reference. This filters
the physical inner mask before reading its rows. -/
def auxiliaryLiftFirstRetainedOwnerFaces {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
    (d : AuxiliaryLiftFirstRawOwner X) : Set (CylOrientedFace (auxiliaryPeriodMap S)) :=
  auxiliaryLiftFirstRawOwnerFaces X d ∩
    (cylOrientedFace (auxiliaryPeriodMap S) '' orientedReferenceFaces (auxiliaryReference S))

variable {S : InterfaceMatchingSector} (X : AuxiliaryInterfaceHistory S)
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "G" => auxiliaryPeriodMap S

/-- For an actual copied history, the retained physical face orbits of every
original owner come from the same common-lift mask. The two copies retain
exactly the same inner faces on the matching reference. -/
theorem auxiliaryLiftFirst_historyCopy_retainedOwnerMasks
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
    let A : Cube := (a, a, a)
    let B : Cube := (b, b, b)
    let W := P.liftComponent root
    ∃ Y : AuxiliaryInterfaceHistory S',
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.lower.intermediate Y.history.lower.intermediate ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.lower.finalSurface Y.history.lower.finalSurface ∧
      AuxiliaryStageCopySupport S'.planeMatching W A B (auxiliaryReference S)
        X.history.interface Y.history.interface ∧
      ∃ e : AuxiliaryLiftFirstRawOwner X ≃ AuxiliaryLiftFirstRawOwner Y,
        (∀ d, AuxiliaryLiftFirstRootedFaceCopy G G' W (A - B)
          (auxiliaryLiftFirstRetainedOwnerFaces X d) (auxiliaryLiftFirstRetainedOwnerFaces Y (e d))) := by
  intro S' G' a b A B W
  obtain ⟨Y, hH, hJ, hI, e, hm, _⟩ :=
    auxiliaryLiftFirst_historyCopy_rawOwnerOverlap X P hP root hM hW N hN h₃M h₃N height
  have hA : diagProj A = 0 := by simp [A, a, diagProj]
  have refCopy (c : Cube) (hc : MeetsW W c) :
      auxiliaryReference S' (c + (A - B)) = auxiliaryReference S c := by
    have hca : MeetsW W (c + A) := by
      obtain ⟨j, hj⟩ := hc
      exact ⟨j, by rwa [hexTri_vertical _ _ hA]⟩
    have hh := auxiliaryRootedReference_spin_eq_of_meets S.planeMatching S'.planeMatching
      P hM hN root height (c + A) hca
    change auxiliaryReference S (c + A - A) = auxiliaryReference S' (c + A - B) at hh
    rw [add_sub_cancel_right, add_sub_assoc] at hh
    exact hh.symm
  exact ⟨Y, hH, hJ, hI, e, fun d => rootedFaceCopy_inter_reference
    (auxiliaryReference_periodic S) (auxiliaryReference_periodic S') refCopy (hm d)⟩

end TiltedIsing.Impl.RG
