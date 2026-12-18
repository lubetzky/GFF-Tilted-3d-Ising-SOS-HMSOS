-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedExceptionalMassBound
public import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsAttachment
public import TiltedIsing.Impl.Interface.HistoryTriangleSupport
public import TiltedIsing.Impl.Interface.ConnectedCarrierUnion

/-! # Triangle footprints of reference faces on the diagonal torus

See the proof of Proposition 3.10 [`prop:periodic-witness`]; Lemma 3.16 [`lem:sos-carried-components`]; the proof of Lemma 3.24 [`lem:interface-components`]: the faces of a monotone periodic
reference surface project to the tiles of a perfect matching of the honeycomb torus, so distinct
reference faces have disjoint triangle pairs. This is the quotient version of
`referenceFootprints_triangleSupport_disjoint` (which is stated on the common lift) and is the
geometric input of the connecting-union estimate for the interface marked law (compatible groups
have disjoint triangle footprints; the face count of a pattern is at most its triangle count).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- **Distinct reference faces have disjoint quotient triangle pairs** (quotient form of the
perfect-matching property of a monotone reference). -/
theorem interfaceReferenceFaces_triangles_disjoint {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    (hφ : IsMonotoneSurface φ.1) {q q' : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)}
    (hq : q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) (hq' : q' ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (hne : q ≠ q') :
    Disjoint (interfaceQuotientPlaquetteTriangles q.1) (interfaceQuotientPlaquetteTriangles q'.1) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  obtain ⟨r, hr, rfl⟩ := hq
  obtain ⟨r', hr', rfl⟩ := hq'
  have hv1 : v ∈ quotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) r.1 := by
    have := hv
    simp only [quotientOrientedFace] at this
    rwa [interfaceQuotientPlaquetteTriangles_mk] at this
  have hv2 : v ∈ quotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) r'.1 := by
    have := hv'
    simp only [quotientOrientedFace] at this
    rwa [interfaceQuotientPlaquetteTriangles_mk] at this
  -- planar representatives of the shared triangle
  have hv1' : ∃ u ∈ ({(plaquetteEdge r.1.1 r.1.2).1, (plaquetteEdge r.1.1 r.1.2).2} : Set HexVertex),
      quotientHex (diagonalLattice n Θ₁ Θ₂) u = v := by
    simp only [quotientPlaquetteTriangles, Finset.mem_insert, Finset.mem_singleton] at hv1
    rcases hv1 with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  have hv2' : ∃ u ∈ ({(plaquetteEdge r'.1.1 r'.1.2).1, (plaquetteEdge r'.1.1 r'.1.2).2} : Set HexVertex),
      quotientHex (diagonalLattice n Θ₁ Θ₂) u = v := by
    simp only [quotientPlaquetteTriangles, Finset.mem_insert, Finset.mem_singleton] at hv2
    rcases hv2 with rfl | rfl
    · exact ⟨_, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, rfl⟩
  obtain ⟨u, hu, rfl⟩ := hv1'
  obtain ⟨u', hu', huu⟩ := hv2'
  rw [quotientHex_eq_iff] at huu
  obtain ⟨hd, hcol⟩ := huu
  rw [diagonalLattice_eq_map] at hd
  obtain ⟨γ₀, hγ₀, hγu₀⟩ := hd
  obtain ⟨M, hM⟩ := φ.property
  have hγ : -γ₀ ∈ physicalLattice n Θ₁ Θ₂ := (physicalLattice n Θ₁ Θ₂).neg_mem hγ₀
  have hγu : diagonalProjection (-γ₀) = u.1 - u'.1 := by
    rw [map_neg, hγu₀, neg_sub]
  generalize -γ₀ = γ at hγ hγu
  let r'' : OrientedReferenceFace := ((r'.1.1 + γ, r'.1.2), r'.2)
  have hper : (QuotientAddGroup.mk (r'.1.1 + γ) :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) = QuotientAddGroup.mk r'.1.1 := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [interface_quotientPhysicalPeriods]
    simpa using hγ
  have he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r'' =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r' :=
    Prod.ext (Prod.ext hper rfl) rfl
  have hr'' : r'' ∈ orientedReferenceFaces φ.1 :=
    (orientedReferenceFaces_mem_of_orbit_eq n Θ₁ Θ₂ M φ.1 hM r'' r' he).mpr hr'
  have hu'' : u ∈ projectedFootprintTriangleSupport {r''} := by
    refine ⟨r'', rfl, ?_⟩
    have hpl := plaquetteEdge_translate r'.1.1 γ r'.1.2
    have hshift : translateHex (diagProj γ) u' = u := by
      have h1 : diagProj γ = u.1 - u'.1 := hγu
      ext <;> simp [translateHex, h1, hcol]
    change u = (plaquetteEdge (r'.1.1 + γ) r'.1.2).1 ∨ u = (plaquetteEdge (r'.1.1 + γ) r'.1.2).2
    rw [hpl]
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hu'
    rcases hu' with rfl | rfl
    · exact Or.inl hshift.symm
    · exact Or.inr hshift.symm
  have hu1 : u ∈ projectedFootprintTriangleSupport {r} := by
    refine ⟨r, rfl, ?_⟩
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    exact hu
  by_cases hrr : r = r''
  · exact hne (by rw [hrr]; exact he)
  · have hdisj := referenceFootprints_triangleSupport_disjoint φ hφ {r} {r''}
      (Set.singleton_subset_iff.mpr hr) (Set.singleton_subset_iff.mpr hr'')
      (Set.disjoint_singleton.mpr hrr)
    exact Set.disjoint_left.mp hdisj hu1 hu''

/-- The triangle footprint of a face set is the quotient triangle support of its pattern. -/
theorem interfaceFaceFootprint_coe (P : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
    (interfaceFaceFootprint P : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) =
      interfaceQuotientPatternTriangles (P : Set (InterfaceFaceOf n Θ₁ Θ₂)) := by
  ext t
  rw [Finset.mem_coe, mem_interfaceFaceFootprint, mem_interfaceQuotientPatternTriangles_iff]
  simp only [Finset.mem_coe]

/-- Distinct sets of reference faces have disjoint triangle footprints. -/
theorem interfaceFaceFootprint_disjoint_of_reference {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    (hφ : IsMonotoneSurface φ.1) {P Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)}
    (hP : ∀ q ∈ P, q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (hQ : ∀ q ∈ Q, q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) (h : Disjoint P Q) :
    Disjoint (interfaceFaceFootprint P) (interfaceFaceFootprint Q) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  obtain ⟨q, hqP, hq⟩ := mem_interfaceFaceFootprint.mp ht
  obtain ⟨q', hqQ, hq'⟩ := mem_interfaceFaceFootprint.mp ht'
  have hne : q ≠ q' := fun e => Finset.disjoint_left.mp h hqP (e ▸ hqQ)
  exact Finset.disjoint_left.mp
    (interfaceReferenceFaces_triangles_disjoint hφ (hP q hqP) (hQ q' hqQ) hne) hq hq'

/-- A set of reference faces has exactly twice as many footprint triangles as faces. -/
theorem interfaceFaceFootprint_card_of_reference {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    (hφ : IsMonotoneSurface φ.1) {P : Finset (InterfaceFaceOf n Θ₁ Θ₂)}
    (hP : ∀ q ∈ P, q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1) :
    (interfaceFaceFootprint P).card = 2 * P.card := by
  unfold interfaceFaceFootprint
  rw [Finset.card_biUnion]
  · simp [interfaceQuotientPlaquetteTriangles_card, Nat.mul_comm]
  · intro q hq q' hq' hne
    exact interfaceReferenceFaces_triangles_disjoint hφ (hP q hq) (hP q' hq') hne

/-- Overlap-connected unions of faces sets with connected footprints have connected footprint
(two faces sets sharing a face share a triangle). See the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
theorem interfaceFaceFootprint_biUnion_connected {ι : Type*} (I : Finset ι)
    (Q : ι → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (hconn : ∀ i ∈ I, ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint (Q i) : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected)
    (hI : ((overlapGraph Q).induce (I : Set ι)).Connected) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint (EnlargedGas.mixedFamilyPattern Q I) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
  have hU := carrierUnion_connected_of_edgeUnions ((overlapGraph Q).induce (I : Set ι))
    (honeycombTorus n Θ₁ Θ₂)
    (fun a : ↥(I : Set ι) =>
      (interfaceFaceFootprint (Q a.1) : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    hI (fun a => hconn a.1 a.2) (by
      intro a b hab
      obtain ⟨x, hxa, hxb⟩ := interfaceFaceFootprint_overlap hab.2
      exact SimpleGraph.induce_union_connected (hconn a.1 a.2).preconnected
        (hconn b.1 b.2).preconnected ⟨x, hxa, hxb⟩)
  have heq : (interfaceFaceFootprint (EnlargedGas.mixedFamilyPattern Q I) :
      Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) =
      ⋃ a : ↥(I : Set ι),
        (interfaceFaceFootprint (Q a.1) : Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
    ext t
    simp only [Finset.mem_coe, mem_interfaceFaceFootprint, EnlargedGas.mixedFamilyPattern,
      Finset.mem_biUnion, Set.mem_iUnion, Subtype.exists, exists_prop]
    constructor
    · rintro ⟨q, ⟨i, hi, hq⟩, ht⟩
      exact ⟨i, hi, q, hq, ht⟩
    · rintro ⟨i, hi, q, hq, ht⟩
      exact ⟨q, ⟨i, hi, hq⟩, ht⟩
  rw [heq]
  exact hU

end
end TiltedIsing.Impl.Interface
