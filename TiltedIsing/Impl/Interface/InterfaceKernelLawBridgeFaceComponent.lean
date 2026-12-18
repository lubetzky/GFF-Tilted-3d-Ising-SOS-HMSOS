-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeComponent
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartExpandedCopy
public import TiltedIsing.Impl.Interface.InterfacePlanarWindowReanchorLabels
import TiltedIsing.Impl.Sos.SosMixedEnvelopesTranslationEquiv

/-! # Face representatives for actual group components

The projected triangles of the enlarged face pattern are the group footprint
used by the encoder (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

private theorem bridge_footprintTriangleImage_eq
    (n a b : ℕ+) (A : Set OrientedReferenceFace) :
    quotientHex (diagonalLattice n a b) '' projectedFootprintTriangleSupport A =
      interfaceQuotientPatternTriangles (quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' A) := by
  ext v
  rw [mem_interfaceQuotientPatternTriangles_iff]
  constructor
  · rintro ⟨t, ⟨q, hq, ht⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, quotientHex_mem_interfaceQuotientPlaquetteTriangles q.1 t (by
      simpa [projectedPlaquetteTriangles] using ht)⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, hv⟩
    have hqv : v ∈ quotientPlaquetteTriangles q.1 := by
      rw [← interfaceQuotientPlaquetteTriangles_mk q.1]
      exact hv
    have hv' : v = quotientHex (diagonalLattice n a b) (plaquetteEdge q.1.1 q.1.2).1 ∨
        v = quotientHex (diagonalLattice n a b) (plaquetteEdge q.1.1 q.1.2).2 := by
      simpa [quotientPlaquetteTriangles] using hqv
    rcases hv' with rfl | rfl
    · exact ⟨_, ⟨q, hq, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, ⟨q, hq, Or.inr rfl⟩, rfl⟩

private theorem bridge_groupTriangles_eq_of_faces {m c d : ℕ+} {N : RootingVolumeTorusTiling m c d}
      (e : Finset (InterfaceAtomOf N) → Finset (InterfaceFaceOf m c d))
      (H : InterfaceGroupOf N) (Q : Set OrientedReferenceFace)
      (hf : (EnlargedGas.mixedFamilyPattern e H : Set _) =
        quotientOrientedFace (tiltedTorusQuotientCarrier m c d) '' Q) :
    interfaceGroupTriangles e H = quotientHex (diagonalLattice m c d) ''
        projectedFootprintTriangleSupport Q := by
  rw [bridge_footprintTriangleImage_eq, ← hf]
  ext v
  simp [interfaceGroupTriangles, mem_interfaceQuotientPatternTriangles_iff]

/-- The lifted component of an actual group stays in its face representative
when the representative and its one-step neighbourhood embed. -/
theorem interfaceGroup_planarComponent_subset_of_embedded_faces
    {n a b : ℕ+} {M : RootingVolumeTorusTiling n a b}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (g : InterfaceGroupOf M)
    (A : Set HexVertex) (F : Set OrientedReferenceFace) (x : ℤ × ℤ)
    (hx : blackVertex x ∈ A) (hT : projectedFootprintTriangleSupport F ⊆ A)
    (hstar : ∀ u ∈ projectedFootprintTriangleSupport F, ∀ v, honeycomb.Adj u v → v ∈ A)
    (hi : Set.InjOn (quotientHex (diagonalLattice n a b)) A)
    (hF : (EnlargedGas.mixedFamilyPattern enl g : Set _) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F) :
    planarComponent (diagonalLattice n a b) (interfaceGroupTriangles enl g) (blackVertex x) ⊆
      projectedFootprintTriangleSupport F := by
  rw [bridge_groupTriangles_eq_of_faces enl g F hF]
  let π := quotientHex (diagonalLattice n a b)
  let T := projectedFootprintTriangleSupport F
  have inT {v : HexVertex} (hv : v ∈ A) (hm : π v ∈ π '' T) : v ∈ T := by
    obtain ⟨w, hw, he⟩ := hm
    exact hi (hT hw) hv he ▸ hw
  intro v hv
  have hroot := inT hx hv.1
  have hp := hv.2
  induction hp with
  | refl => exact hroot
  | @tail w v hp hwv ih => exact inT (hstar w (ih ⟨hv.1, hp⟩) v hwv.2.2) hwv.2.1

/-- A common face representative identifies the actual group component on
an injective one-step triangle patch. -/
theorem interfaceGroup_planarComponent_eq_of_common_faces
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enl' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (G : InterfaceGroupOf M) (G' : InterfaceGroupOf M')
    (A : Set HexVertex) (F : Set OrientedReferenceFace) (x : ℤ × ℤ)
    (hx : blackVertex x ∈ A) (hT : projectedFootprintTriangleSupport F ⊆ A)
    (hstar : ∀ u ∈ projectedFootprintTriangleSupport F, ∀ v, honeycomb.Adj u v → v ∈ A)
    (hi : Set.InjOn (quotientHex (diagonalLattice n a b)) A)
    (hi' : Set.InjOn (quotientHex (diagonalLattice n' a' b')) A)
    (hF : (EnlargedGas.mixedFamilyPattern enl G : Set _) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F)
    (hF' : (EnlargedGas.mixedFamilyPattern enl' G' : Set _) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') '' F) :
    planarComponent (diagonalLattice n a b) (interfaceGroupTriangles enl G) (blackVertex x) =
      planarComponent (diagonalLattice n' a' b') (interfaceGroupTriangles enl' G') (blackVertex x) := by
  exact interfaceGroup_planarComponent_eq_of_embedded_patch enl enl' G G' A _ x hx hT hstar hi hi'
    (bridge_groupTriangles_eq_of_faces enl G F hF)
    (bridge_groupTriangles_eq_of_faces enl' G' F hF')

/-- A common face representative identifies the actual group component on
an injective one-step triangle patch after undoing a diagonal translation. -/
theorem interfaceGroup_planarComponent_eq_of_reanchored_faces
    {n a b n' a' b' : ℕ+}
    {M : RootingVolumeTorusTiling n a b} {M' : RootingVolumeTorusTiling n' a' b'}
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n a b))
    (enl' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n' a' b'))
    (G : InterfaceGroupOf M) (G' : InterfaceGroupOf M')
    (A : Set HexVertex) (F : Set OrientedReferenceFace) (x : ℤ × ℤ) (J : ℤ)
    (hx : blackVertex x ∈ A) (hT : projectedFootprintTriangleSupport F ⊆ A)
    (hstar : ∀ u ∈ projectedFootprintTriangleSupport F, ∀ v, honeycomb.Adj u v → v ∈ A)
    (hi : Set.InjOn (quotientHex (diagonalLattice n a b)) A)
    (hi' : Set.InjOn (quotientHex (diagonalLattice n' a' b')) A)
    (hF : (EnlargedGas.mixedFamilyPattern enl G : Set _) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F)
    (hF' : (EnlargedGas.mixedFamilyPattern enl' G' : Set _) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') ''
        (sosMixedTranslateOrientedFace J ⁻¹' F)) :
    planarComponent (diagonalLattice n a b) (interfaceGroupTriangles enl G) (blackVertex x) =
      planarComponent (diagonalLattice n' a' b') (interfaceGroupTriangles enl' G') (blackVertex x) := by
  have hproj (q : OrientedReferenceFace) :
      projectedPlaquetteTriangles (sosMixedTranslateOrientedFace J q).1 =
        projectedPlaquetteTriangles q.1 :=
    projectedPlaquetteTriangles_diagonalTranslate J q.1
  have hsupport : projectedFootprintTriangleSupport
      (sosMixedTranslateOrientedFace J ⁻¹' F) = projectedFootprintTriangleSupport F := by
    ext v
    constructor
    · rintro ⟨q, hq, hv⟩
      refine ⟨sosMixedTranslateOrientedFace J q, hq, ?_⟩
      have hm : v ∈ projectedPlaquetteTriangles q.1 := by
        simpa [projectedPlaquetteTriangles] using hv
      rw [← hproj q] at hm
      simpa [projectedPlaquetteTriangles] using hm
    · rintro ⟨q, hq, hv⟩
      obtain ⟨u, hu⟩ := (sosMixedTranslateOrientedFaceEquiv J).surjective q
      change sosMixedTranslateOrientedFace J u = q at hu
      subst q
      refine ⟨u, hq, ?_⟩
      have hm : v ∈ projectedPlaquetteTriangles (sosMixedTranslateOrientedFace J u).1 := by
        simpa [projectedPlaquetteTriangles] using hv
      rw [hproj u] at hm
      simpa [projectedPlaquetteTriangles] using hm
  exact interfaceGroup_planarComponent_eq_of_embedded_patch enl enl' G G' A _ x hx hT hstar hi hi'
    (bridge_groupTriangles_eq_of_faces enl G F hF)
    (by rw [bridge_groupTriangles_eq_of_faces enl' G' _ hF', hsupport])

end
end TiltedIsing.Impl.Interface
