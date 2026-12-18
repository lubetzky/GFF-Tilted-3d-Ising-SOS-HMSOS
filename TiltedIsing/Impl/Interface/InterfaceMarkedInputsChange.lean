-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedInputsGroups
public import TiltedIsing.Impl.Interface.InterfaceGroupCubeLocality

/-! # Connection inputs of the interface marked law, group side (part 2): changed faces

 (the change count `|I_G ∆ φ| ≤ 2|P| + E`) and
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (a mark meets every neighboring group footprint): the fields `change_card`
and `change_footprint` of `InterfaceMarkedConnectionInputs`, proved from the symmetric
difference bound of a complete history (`interfaceHistory_symmetricDifferenceBound`), the
independent insertion of a group (`interfaceBudgetComposeHistory`) and the cube-level ownership of
changed cubes (`interfaceGroupSurface_owner`, `interfaceAtom_changedCube_projection`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

section Bonds

/-- A bond whose oriented face is a reference face of `σ` but not of `τ` has an endpoint cube on
which `σ` and `τ` differ (the face status and orientation are functions of the two end spins). -/
theorem interface_endpointChanged_of_face_mem_sdiff {σ τ : Cube → Bool} {r : OrientedReferenceFace}
    (hσ : r ∈ orientedReferenceFaces σ) (hτ : r ∉ orientedReferenceFaces τ) :
    σ r.1.1 ≠ τ r.1.1 ∨ σ (r.1.1 + TiltedIsing.unitVec r.1.2) ≠ τ (r.1.1 + TiltedIsing.unitVec r.1.2) := by
  by_contra hcon
  push Not at hcon
  apply hτ
  obtain ⟨hs1, hs2⟩ := hσ
  refine ⟨?_, ?_⟩
  · unfold IsReferencePlaquette at *
    rw [← hcon.1, ← hcon.2]
    exact hs1
  · rw [← hcon.1]
    exact hs2

/-- The triangles of the plaquette of a bond lie in the projection of its lower endpoint cube. -/
theorem projectedPlaquetteTriangles_subset_cubeProjection_left (b : Bond) :
    projectedPlaquetteTriangles b ⊆ cubeProjectionTriangles b.1 := by
  intro v hv
  unfold cubeProjectionTriangles
  refine Finset.mem_biUnion.mpr ⟨(b.2, true), Finset.mem_univ _, ?_⟩
  simpa [cubeBoundaryBond] using hv

/-- The triangles of the plaquette of a bond lie in the projection of its upper endpoint cube. -/
theorem projectedPlaquetteTriangles_subset_cubeProjection_right (b : Bond) :
    projectedPlaquetteTriangles b ⊆ cubeProjectionTriangles (b.1 + TiltedIsing.unitVec b.2) := by
  intro v hv
  unfold cubeProjectionTriangles
  refine Finset.mem_biUnion.mpr ⟨(b.2, false), Finset.mem_univ _, ?_⟩
  simpa [cubeBoundaryBond] using hv

end Bonds

section Groups

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Face" => QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)

/-- The quotient triangles of a planar triangle set of a bond's plaquette are triangles of the
bond's plaquette orbit. -/
theorem interfaceQuotientPlaquetteTriangles_mk_mem {b : Bond}
    {t : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (ht : t ∈ interfaceQuotientPlaquetteTriangles (QuotientAddGroup.mk b.1, b.2)) :
    ∃ u ∈ projectedPlaquetteTriangles b, quotientHex (diagonalLattice n Θ₁ Θ₂) u = t := by
  rw [interfaceQuotientPlaquetteTriangles_mk] at ht
  simp only [quotientPlaquetteTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact ⟨_, by simp [projectedPlaquetteTriangles], rfl⟩
  · exact ⟨_, by simp [projectedPlaquetteTriangles], rfl⟩

/-- The footprint of a pattern is monotone in the pattern. -/
theorem interfaceFaceFootprint_mono {P Q : Finset (InterfaceFaceOf n Θ₁ Θ₂)} (h : P ⊆ Q) :
    interfaceFaceFootprint P ⊆ interfaceFaceFootprint Q := by
  intro t ht
  obtain ⟨q, hq, hqt⟩ := mem_interfaceFaceFootprint.mp ht
  exact mem_interfaceFaceFootprint.mpr ⟨q, h hq, hqt⟩

/-- A cube changed by the isolated history of an atom has its projection (as quotient triangles)
inside the footprint of the atom's expanded pattern (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem interfaceAtom_changedCube_footprint (G : Atom) (c : Cube)
    (hc : G.history.interface c ≠ φ.1 c) :
    ∀ u ∈ cubeProjectionTriangles c, quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈
      interfaceFaceFootprint (interfacePerturbedExpandedPattern G) := by
  intro u hu
  have hsub := interfaceAtom_changedCube_projection G c hc (Finset.mem_coe.mpr hu)
  have hq : quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈ interfaceQuotientPatternTriangles
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        interfaceExpandedFootprint G.history G.component) := by
    rw [interfaceQuotientPatternTriangles_image_eq]
    exact ⟨u, hsub, rfl⟩
  have hc' : ((interfacePerturbedExpandedPattern G : Finset Face) : Set Face) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        interfaceExpandedFootprint G.history G.component := by
    rw [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset]
  rw [← hc'] at hq
  have : quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈
      (interfaceFaceFootprint (interfacePerturbedExpandedPattern G) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) := by
    rw [interfaceFaceFootprint_coe]
    exact hq
  exact this

/-- The expanded pattern of an atom of a group lies in the enlarged pattern of the group. -/
theorem interfaceAtomPattern_subset_group {enl : Finset Atom → Finset Face} {B : Finset Atom}
    (hcover : mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enl B)
    {g : Finset (Finset Atom)} (hBg : B ∈ g) {G : Atom} (hG : G ∈ B) :
    interfacePerturbedExpandedPattern G ⊆ mixedFamilyPattern enl g := by
  intro q hq
  refine Finset.mem_biUnion.mpr ⟨B, hBg, hcover ?_⟩
  exact Finset.mem_biUnion.mpr ⟨G, hG, hq⟩

/-- A cube changed by the surface of a regrouped group has its projection inside the footprint of
the group's enlarged pattern (§3.3.6 [`sec:interface-perturbed-projected-history`]: the changed cubes of the atoms of the group, owned
by the atoms, project into their expanded footprints). -/
theorem interfaceGroup_changedCube_footprint {enl : Finset Atom → Finset Face}
    (hE : InterfaceEnlargementProps enl) (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    {g : Finset (Finset Atom)} (hg : g ∈ interfaceHistoryGroups enl X) (c : Cube)
    (hc : (interfaceGroupSurface g).1 c ≠ φ.1 c) :
    ∀ u ∈ cubeProjectionTriangles c, quotientHex (diagonalLattice n Θ₁ Θ₂) u ∈
      interfaceFaceFootprint (mixedFamilyPattern enl g) := by
  intro u hu
  rcases interfaceGroupSurface_owner enl X g hg c with ⟨G, hG, -, hs, -⟩ | ⟨hsφ, -⟩
  · obtain ⟨B, hBg, hGB⟩ := Finset.mem_biUnion.mp hG
    have hne : G.history.interface c ≠ φ.1 c := by rw [← hs]; exact hc
    exact interfaceFaceFootprint_mono
      (interfaceAtomPattern_subset_group (hE.cover B) hBg hGB)
      (interfaceAtom_changedCube_footprint G c hne u hu)
  · exact absurd hsφ hc

/-- **Changed plaquettes lie in the group footprint** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): every plaquette
changed by a regrouped group (a contact plaquette of the group's own interface or of the reference,
but not of both) has both its quotient triangles in the triangle footprint of the group's enlarged
pattern. -/
theorem interfaceGroupContactChange'_triangles_subset {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    {enl : Finset Atom → Finset Face} (hE : InterfaceEnlargementProps enl)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    {g : Finset (Finset Atom)} (hg : g ∈ interfaceHistoryGroups enl X)
    {p : U.family.Plaquette (interfacePhysicalContactWorld U hn M)}
    (hp : p ∈ interfaceGroupContactChange' U hn M hM g) :
    interfaceQuotientPlaquetteTriangles ((interfacePhysicalPlaquetteEquiv U hn M hM).symm p) ⊆
      interfaceFaceFootprint (mixedFamilyPattern enl g) := by
  let f : Face → U.family.Plaquette (interfacePhysicalContactWorld U hn M) :=
    fun q => interfacePhysicalPlaquetteEquiv U hn M hM q.1
  have hp' : p ∈ ((interfacePhysicalContactFaces U hn M hM (interfaceGroupSurface g) :
        Finset _) : Set _) ∆ ((interfacePhysicalContactFaces U hn M hM φ : Finset _) : Set _) := by
    rw [← Finset.coe_symmDiff]
    exact hp
  rw [coe_interfacePhysicalContactFaces, coe_interfacePhysicalContactFaces] at hp'
  obtain ⟨q, hq, rfl⟩ := image_symmetricDifference_subset f _ _ hp'
  have hsymm : (interfacePhysicalPlaquetteEquiv U hn M hM).symm (f q) = q.1 := by
    simp only [f, Equiv.symm_apply_apply]
  rw [hsymm]
  -- an endpoint cube of the plaquette is changed by the group
  have hchg : ∃ r : OrientedReferenceFace,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = q ∧
      ((interfaceGroupSurface g).1 r.1.1 ≠ φ.1 r.1.1 ∨
        (interfaceGroupSurface g).1 (r.1.1 + TiltedIsing.unitVec r.1.2) ≠
          φ.1 (r.1.1 + TiltedIsing.unitVec r.1.2)) := by
    rcases hq with ⟨⟨r, hr, hrq⟩, hnot⟩ | ⟨⟨r, hr, hrq⟩, hnot⟩
    · refine ⟨r, hrq, ?_⟩
      have hrφ : r ∉ orientedReferenceFaces φ.1 := fun h => hnot ⟨r, h, hrq⟩
      rcases interface_endpointChanged_of_face_mem_sdiff hr hrφ with h | h
      · exact Or.inl h
      · exact Or.inr h
    · refine ⟨r, hrq, ?_⟩
      have hrσ : r ∉ orientedReferenceFaces (interfaceGroupSurface g).1 :=
        fun h => hnot ⟨r, h, hrq⟩
      rcases interface_endpointChanged_of_face_mem_sdiff hr hrσ with h | h
      · exact Or.inl (Ne.symm h)
      · exact Or.inr (Ne.symm h)
  obtain ⟨r, hrq, hr⟩ := hchg
  intro t ht
  rw [← hrq] at ht
  obtain ⟨u, hu, rfl⟩ := interfaceQuotientPlaquetteTriangles_mk_mem (b := r.1) ht
  rcases hr with hr | hr
  · exact interfaceGroup_changedCube_footprint hE X hg _ hr u
      (projectedPlaquetteTriangles_subset_cubeProjection_left r.1 hu)
  · exact interfaceGroup_changedCube_footprint hE X hg _ hr u
      (projectedPlaquetteTriangles_subset_cubeProjection_right r.1 hu)

/-- **Field `change_card`**: a regrouped group changes at most
`2|P| + E` contact plaquettes, where `|P|` is bounded by the number of footprint triangles and `E` is
the energy of the group (sum of the allocated energies of its atoms). The group's own composed
interface is the independent insertion of its atoms, whose old footprints lie in the enlarged
pattern; the face count is the symmetric-difference bound of a complete history
(`interfaceHistory_symmetricDifferenceBound`), and distinct reference faces have disjoint triangle
pairs (`interfaceReferenceFaces_triangles_disjoint`). -/
theorem interfaceGroupContactChange'_card_le {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    {enl : Finset Atom → Finset Face} (hE : InterfaceEnlargementProps enl)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    {g : Finset (Finset Atom)} (hg : g ∈ interfaceHistoryGroups enl X) :
    ((interfaceGroupContactChange' U hn M hM g).card : ℝ) ≤
      2 * ((interfaceFaceFootprint (mixedFamilyPattern enl g)).card : ℝ) +
        interfacePerturbedGroupEnergy g := by
  obtain ⟨S', hS', hsurf⟩ := interfaceGroupSurface_eq_compose enl X g hg
  have hWφ : ((mixedFamilyPattern enl g : Finset Face) : Set Face) ⊆
      interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := fun q hq => interfaceGroupPattern_mem_reference hE g hq
  have hcond₁ : ∀ G ∈ g.biUnion id, interfaceBudgetComponentProjectedFootprint G ⊆
      ((mixedFamilyPattern enl g : Finset Face) : Set Face) := by
    intro G hG
    obtain ⟨B, hBg, hGB⟩ := Finset.mem_biUnion.mp hG
    exact (interfacePerturbedExpandedPattern_contains_old G).trans
      (fun q hq => interfaceAtomPattern_subset_group (hE.cover B) hBg hGB hq)
  have hcond₂ : ∀ G ∈ g.biUnion id, ∀ H ∈ g.biUnion id, G ≠ H →
      Disjoint (interfaceBudgetComponentProjectedFootprint G)
        (interfaceBudgetComponentProjectedFootprint H) := by
    rw [← hS']
    exact S'.2.2
  let S'' : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ (mixedFamilyPattern enl g) :=
    ⟨g.biUnion id, hcond₁, hcond₂⟩
  have hheq : interfaceBudgetComposeHistory (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S' =
      interfaceBudgetComposeHistory (mixedFamilyPattern enl g) S'' := by
    obtain ⟨S1, hS1⟩ := S'
    simp only at hS'
    subst hS'
    rfl
  have hσ : interfaceGroupSurface g = (interfaceBudgetComposeHistory
      (mixedFamilyPattern enl g) S'').periodicInterface := by
    apply Subtype.ext
    funext c
    rw [hsurf c, hheq]
    rfl
  have hfoot := interfaceBudgetComposeHistory_footprintsIn (mixedFamilyPattern enl g) S''
  have hsd := (interfaceHistory_symmetricDifferenceBound
    (interfaceBudgetComposeHistory (mixedFamilyPattern enl g) S'') (mixedFamilyPattern enl g)
    hWφ hfoot).2.1
  have hcard := interfacePhysicalContactFaces_difference_card_le U hn M hM
    (interfaceGroupSurface g) φ
  have hc1 : (interfaceGroupContactChange' U hn M hM g).card ≤
      (interfaceQuotientFaces n Θ₁ Θ₂ (interfaceBudgetComposeHistory
        (mixedFamilyPattern enl g) S'').interface ∆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard := by
    have h := hcard
    rw [hσ] at h
    simp only [interfaceGroupContactChange', Finset.symmDiff_def, hσ]
    exact h
  have hexc := interfaceBudgetComposeHistory_energy (mixedFamilyPattern enl g) S''
  have hfp := interfaceFaceFootprint_card_of_reference hφ
    (P := mixedFamilyPattern enl g) (fun q hq => hWφ hq)
  have hc1' : ((interfaceGroupContactChange' U hn M hM g).card : ℝ) ≤
      ((interfaceQuotientFaces n Θ₁ Θ₂ (interfaceBudgetComposeHistory
        (mixedFamilyPattern enl g) S'').interface ∆
          interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard : ℝ) := by exact_mod_cast hc1
  have hE' : (interfaceBudgetComposeHistory (mixedFamilyPattern enl g) S'').excess =
      interfacePerturbedGroupEnergy g := hexc
  rw [hfp]
  push_cast
  linarith

end Groups

end
end TiltedIsing.Impl.Interface
