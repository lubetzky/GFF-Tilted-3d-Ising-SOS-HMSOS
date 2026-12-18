-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeFaceComponent
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartBlockLifts

/-! # Common representatives for regrouped faces

Unions of the common planar enlargements represent the actual regrouped
patterns used by the joint encoder (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- Componentwise common face lifts assemble to a common lift of every
pair of groups whose component membership corresponds. -/
theorem interfaceRegroupedPattern_common_faces_atReference_of_component_lifts
    {n a b n' a' b' : ℕ+}
    {φ : PeriodicTorusSurface n a b} {ψ : PeriodicTorusSurface n' a' b'}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (B : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (B' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ))
    (enl : Finset (@InterfaceProposedGroupHistory n a b φ hφ) → Finset (InterfaceFaceOf n a b))
    (enl' : Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ) → Finset (InterfaceFaceOf n' a' b'))
    (A : Set OrientedReferenceFace)
    (E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'))
    (hE : ∀ D, ∃ T ⊆ A,
      (enl D.1 : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' T ∧
      (enl' (E D).1 : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' T)
    (G : Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ)))
    (G' : Finset (Finset (@InterfaceProposedGroupHistory n' a' b' ψ hψ)))
    (hG : G ⊆ interfacePerturbedExpandedComponents B)
    (hG' : G' ⊆ interfacePerturbedExpandedComponents B')
    (hmem : ∀ D : ↥(interfacePerturbedExpandedComponents B), D.1 ∈ G ↔ (E D).1 ∈ G') :
    ∃ T ⊆ A,
      (EnlargedGas.mixedFamilyPattern enl G : Set _) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' T ∧
      (EnlargedGas.mixedFamilyPattern enl' G' : Set _) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' T := by
  let F := fun D : ↥(interfacePerturbedExpandedComponents B) => Classical.choose (hE D)
  have hf (D : ↥(interfacePerturbedExpandedComponents B)) := Classical.choose_spec (hE D)
  let T : Set OrientedReferenceFace := {x | ∃ D : ↥(interfacePerturbedExpandedComponents B), D.1 ∈ G ∧ x ∈ F D}
  refine ⟨T, ?_, ?_, ?_⟩
  · rintro x ⟨D, _, hx⟩
    exact (hf D).1 hx
  · ext x
    simp only [Finset.mem_coe, EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion, Set.mem_image]
    constructor
    · rintro ⟨D, hD, hx⟩
      let d : ↥(interfacePerturbedExpandedComponents B) := ⟨D, hG hD⟩
      obtain ⟨y, hy, rfl⟩ := (hf d).2.1 ▸ (show x ∈ (enl d.1 : Set _) from hx)
      exact ⟨y, ⟨d, hD, hy⟩, rfl⟩
    · rintro ⟨y, ⟨d, hd, hy⟩, rfl⟩
      refine ⟨d.1, hd, ?_⟩
      change quotientOrientedFace (tiltedTorusQuotientCarrier n a b) y ∈ (↑(enl d.1) : Set (InterfaceFaceOf n a b))
      rw [(hf d).2.1]
      exact Set.mem_image_of_mem _ hy
  · ext x
    simp only [Finset.mem_coe, EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion, Set.mem_image]
    constructor
    · rintro ⟨D, hD, hx⟩
      let d' : ↥(interfacePerturbedExpandedComponents B') := ⟨D, hG' hD⟩
      let d := E.symm d'
      have he : (E d).1 = D := congrArg Subtype.val (E.apply_symm_apply d')
      have hd : d.1 ∈ G := (hmem d).mpr (he ▸ hD)
      have hx' : x ∈ (enl' (E d).1 : Set _) := by simpa [he] using hx
      obtain ⟨y, hy, rfl⟩ := (hf d).2.2 ▸ hx'
      exact ⟨y, ⟨d, hd, hy⟩, rfl⟩
    · rintro ⟨y, ⟨d, hd, hy⟩, rfl⟩
      refine ⟨(E d).1, (hmem d).mp hd, ?_⟩
      change quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') y ∈ (↑(enl' (E d).1) : Set (InterfaceFaceOf n' a' b'))
      rw [(hf d).2.2]
      exact Set.mem_image_of_mem _ hy

/-- Componentwise common face lifts assemble to a common lift of every
pair of groups whose component membership corresponds. -/
theorem interfaceRegroupedPattern_common_faces_of_component_lifts
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enl' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (A : Set OrientedReferenceFace)
    (E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'))
    (hE : ∀ D, ∃ T ⊆ A,
      (enl D.1 : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' T ∧
      (enl' (E D).1 : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' T)
    (G : InterfaceGroupOf M) (G' : InterfaceGroupOf M')
    (hG : G ⊆ interfacePerturbedExpandedComponents B)
    (hG' : G' ⊆ interfacePerturbedExpandedComponents B')
    (hmem : ∀ D : ↥(interfacePerturbedExpandedComponents B), D.1 ∈ G ↔ (E D).1 ∈ G') :
    ∃ T ⊆ A,
      (EnlargedGas.mixedFamilyPattern enl G : Set _) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' T ∧
      (EnlargedGas.mixedFamilyPattern enl' G' : Set _) =
        quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' T :=
  interfaceRegroupedPattern_common_faces_atReference_of_component_lifts B B' enl enl' A E hE
    G G' hG hG' hmem

/-- Matched regrouped components have the same lifted planar component
on a common embedded one-step patch. -/
theorem interfaceRegrouped_planarComponent_eq_of_component_lifts
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enl' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (A : Set OrientedReferenceFace)
    (E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'))
    (hE : ∀ D, ∃ T ⊆ A,
      (enl D.1 : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' T ∧
      (enl' (E D).1 : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' T)
    (G : InterfaceGroupOf M) (G' : InterfaceGroupOf M')
    (hG : G ⊆ interfacePerturbedExpandedComponents B)
    (hG' : G' ⊆ interfacePerturbedExpandedComponents B')
    (hmem : ∀ D : ↥(interfacePerturbedExpandedComponents B), D.1 ∈ G ↔ (E D).1 ∈ G')
    (Q : Set HexVertex) (x : ℤ × ℤ) (hx : blackVertex x ∈ Q)
    (hT : projectedFootprintTriangleSupport A ⊆ Q)
    (hstar : ∀ u ∈ projectedFootprintTriangleSupport A, ∀ v, honeycomb.Adj u v → v ∈ Q)
    (hi : Set.InjOn (quotientHex (diagonalLattice n a b)) Q)
    (hi' : Set.InjOn (quotientHex (diagonalLattice n' a' b')) Q) :
    planarComponent (diagonalLattice n a b) (interfaceGroupTriangles enl G) (blackVertex x) =
      planarComponent (diagonalLattice n' a' b') (interfaceGroupTriangles enl' G') (blackVertex x) := by
  obtain ⟨T, hTA, hF, hF'⟩ :=
    interfaceRegroupedPattern_common_faces_of_component_lifts B B' enl enl' A E hE G G' hG hG' hmem
  have hsub : projectedFootprintTriangleSupport T ⊆ projectedFootprintTriangleSupport A := by
    rintro u ⟨f, hf, hu⟩
    exact ⟨f, hTA hf, hu⟩
  exact interfaceGroup_planarComponent_eq_of_common_faces enl enl' G G' Q T x hx
    (hsub.trans hT) (fun u hu => hstar u (hsub hu)) hi hi' hF hF'

/-- The component-lift comparison applies to the actual second-stage
regrouping, whose members are expanded components. -/
theorem interfaceActualRegrouped_planarComponent_eq_of_component_lifts
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enl' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (A : Set OrientedReferenceFace)
    (E : ↥(interfacePerturbedExpandedComponents B) ≃ ↥(interfacePerturbedExpandedComponents B'))
    (hE : ∀ D, ∃ T ⊆ A,
      (enl D.1 : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' T ∧
      (enl' (E D).1 : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' T)
    (G : ↥(interfacePerturbedRegroupedComponents B enl))
    (G' : ↥(interfacePerturbedRegroupedComponents B' enl'))
    (hmem : ∀ D : ↥(interfacePerturbedExpandedComponents B), D.1 ∈ G.1 ↔ (E D).1 ∈ G'.1)
    (Q : Set HexVertex) (x : ℤ × ℤ) (hx : blackVertex x ∈ Q)
    (hT : projectedFootprintTriangleSupport A ⊆ Q)
    (hstar : ∀ u ∈ projectedFootprintTriangleSupport A, ∀ v, honeycomb.Adj u v → v ∈ Q)
    (hi : Set.InjOn (quotientHex (diagonalLattice n a b)) Q)
    (hi' : Set.InjOn (quotientHex (diagonalLattice n' a' b')) Q) :
    planarComponent (diagonalLattice n a b) (interfaceGroupTriangles enl G.1) (blackVertex x) =
      planarComponent (diagonalLattice n' a' b') (interfaceGroupTriangles enl' G'.1) (blackVertex x) := by
  have hG : G.1 ⊆ interfacePerturbedExpandedComponents B := by
    obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp G.2
    rw [← hC]
    exact EnlargedGas.mixedComponent_subset _ _ C
  have hG' : G'.1 ⊆ interfacePerturbedExpandedComponents B' := by
    obtain ⟨C, hC⟩ := (EnlargedGas.mem_mixedComponents _ _ _).mp G'.2
    rw [← hC]
    exact EnlargedGas.mixedComponent_subset _ _ C
  exact interfaceRegrouped_planarComponent_eq_of_component_lifts B B' enl enl' A E hE
    G.1 G'.1 hG hG' hmem Q x hx hT hstar hi hi'

end
end TiltedIsing.Impl.Interface
