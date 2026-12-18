-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceReferenceFaceGeometry
public import TiltedIsing.Impl.Interface.InterfaceWitnessEnlargementSpec

/-! # Connection inputs of the interface marked law, group side (part 1)

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: the group-side geometric inputs of the connecting-union
estimate (fields `conn_group`, `compat_disjoint`, `forbidden_group` of
`InterfaceMarkedConnectionInputs`), proved from the enlargement properties
(pattern contained in enlargement, enlarged patterns consist of reference faces, connected patterns
stay connected) and the connectedness of expanded
footprints (`interfaceExpandedFootprint_connected`, the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas TiltedIsing.Impl.Transfer
open scoped Classical symmDiff
open scoped InterfaceDiscreteMeasurable
noncomputable section

section Enlargement

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Face" => QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)

/-- The pattern of an atom consists of reference faces (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem interfacePerturbedExpandedPattern_mem_reference (G : Atom) {q : Face}
    (hq : q ∈ interfacePerturbedExpandedPattern G) :
    q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
  rw [interfacePerturbedExpandedPattern, Set.Finite.mem_toFinset] at hq
  obtain ⟨r, hr, rfl⟩ := hq
  exact ⟨r, interfaceExpandedFootprint_subset_reference G.history G.component hr, rfl⟩

/-- The pattern of a family of atoms consists of reference faces. -/
theorem interfaceExpandedFamilyPattern_mem_reference (B : Finset Atom) {q : Face}
    (hq : q ∈ mixedFamilyPattern interfacePerturbedExpandedPattern B) :
    q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
  obtain ⟨G, -, hG⟩ := Finset.mem_biUnion.mp hq
  exact interfacePerturbedExpandedPattern_mem_reference G hG

/-- The footprint of the expanded pattern of an atom is connected (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedPattern_footprint_connected (G : Atom) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint (interfacePerturbedExpandedPattern G) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
  rw [interfaceFaceFootprint_coe]
  have h := interfaceExpandedFootprint_connected G.history G.component
  have hc : ((interfacePerturbedExpandedPattern G : Finset Face) : Set Face) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        interfaceExpandedFootprint G.history G.component := by
    rw [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset]
  rw [hc]
  exact h

/-- Every expanded component (an overlap component of atoms) has connected footprint (Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedComponentPattern_footprint_connected (S : Finset Atom) {B : Finset Atom}
    (hB : B ∈ interfacePerturbedExpandedComponents S) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint (mixedFamilyPattern interfacePerturbedExpandedPattern B) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
  have hpart := mixedComponents_isOverlapPartition (interfacePerturbedExpandedPattern (φ := φ)
    (hφ := hφ)) S
  exact interfaceFaceFootprint_biUnion_connected B interfacePerturbedExpandedPattern
    (fun G _ => interfaceExpandedPattern_footprint_connected G) (hpart.2.1 B hB).2

/-- The three properties of an enlargement used by the connecting-union estimate: it contains the
expanded pattern, consists of reference faces, and preserves connectedness of footprints. -/
structure InterfaceEnlargementProps
    (enl : Finset Atom → Finset Face) : Prop where
  cover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enl B
  ref : ∀ B, ∀ q ∈ enl B, q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1
  conn : ∀ B, ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceQuotientPatternTriangles
        ((mixedFamilyPattern interfacePerturbedExpandedPattern B : Finset Face) : Set Face))).Connected →
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceQuotientPatternTriangles ((enl B : Finset Face) : Set Face))).Connected

/-- The pattern of a group (a union of enlarged components) consists of reference faces. -/
theorem interfaceGroupPattern_mem_reference {enl : Finset Atom → Finset Face}
    (hE : InterfaceEnlargementProps enl) (g : Finset (Finset Atom)) {q : Face}
    (hq : q ∈ mixedFamilyPattern enl g) : q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
  obtain ⟨B, -, hB⟩ := Finset.mem_biUnion.mp hq
  exact hE.ref B q hB

/-- **Field `compat_disjoint`** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): groups with disjoint enlarged
patterns have disjoint triangle footprints, because their patterns consist of faces of the tiling
(distinct faces of a tiling have disjoint triangle pairs). -/
theorem interfaceGroup_footprints_disjoint {enl : Finset Atom → Finset Face}
    (hE : InterfaceEnlargementProps enl) (hφ' : IsMonotoneSurface φ.1)
    (g h : Finset (Finset Atom))
    (hgh : Disjoint (mixedFamilyPattern enl g) (mixedFamilyPattern enl h)) :
    Disjoint (interfaceFaceFootprint (mixedFamilyPattern enl g))
      (interfaceFaceFootprint (mixedFamilyPattern enl h)) :=
  interfaceFaceFootprint_disjoint_of_reference hφ'
    (fun _ hq => interfaceGroupPattern_mem_reference hE g hq)
    (fun _ hq => interfaceGroupPattern_mem_reference hE h hq) hgh

/-- **Field `conn_group`** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]; the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]): the triangle footprint of the
enlarged pattern of a regrouped group is connected. The group is an overlap component of enlarged
expanded components (each with connected footprint by the enlargement hypothesis and the connectedness of expanded footprints), and overlapping patterns have overlapping footprints. -/
theorem interfaceGroup_footprint_connected {enl : Finset Atom → Finset Face}
    (hE : InterfaceEnlargementProps enl) (S : Finset Atom) {g : Finset (Finset Atom)}
    (hg : g ∈ interfacePerturbedRegroupedComponents S enl) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (interfaceFaceFootprint (mixedFamilyPattern enl g) :
        Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))).Connected := by
  have hpart := mixedComponents_isOverlapPartition enl (interfacePerturbedExpandedComponents S)
  have hsub : g ⊆ interfacePerturbedExpandedComponents S := by
    obtain ⟨K, rfl⟩ := (mem_mixedComponents enl _ g).mp hg
    exact mixedComponent_subset enl _ K
  refine interfaceFaceFootprint_biUnion_connected g enl (fun B hB => ?_) (hpart.2.1 g hg).2
  rw [interfaceFaceFootprint_coe]
  exact hE.conn B (by
    rw [← interfaceFaceFootprint_coe]
    exact interfaceExpandedComponentPattern_footprint_connected S (hsub hB))

end Enlargement

section Spec

/-- The three unconditional properties of a witness enlargement at every perturbation, temperature and
physical tiling: clause (i) (the enlargement contains the expanded pattern), the reference-face clause
(the enlarged pattern consists of faces of the reference interface) and clause (iv) (a connected pattern
footprint gives a connected enlargement footprint). Clause (iii) (the added
set is carried by a six-class witness of size at least `interfaceHistoryBudget β`) is not used by the
connecting-union estimate. These hold unconditionally for the concrete enlargement 
(`interfaceWitnessEnlargement_cover`, `_subset_reference`, `_connected`). -/
def InterfaceEnlargementPropsAll (enlarge : InterfaceSixClassEnlargement) : Prop :=
  ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂),
    InterfaceEnlargementProps (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) (enlarge U β M)

end Spec

end
end TiltedIsing.Impl.Interface
