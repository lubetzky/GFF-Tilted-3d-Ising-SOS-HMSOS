-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceContactToggleLocality
public import TiltedIsing.Impl.Interface.InterfaceInsertionLayers
import TiltedIsing.Impl.Interface.ExpandedFootprintCoverage

/-! # Cube-level locality of the regrouped groups of a complete history

§3.3.3 [`sec:interface-components`] (base components), §3.3.6 [`sec:interface-perturbed-projected-history`] (expanded footprints),
§4 [`sec:model-grassmann`] (regrouping into independently insertable groups) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the switching
joins a mark to the groups whose changed plaquettes meet its footprint).

This file proves `InterfaceGroupCubeLocality enlarge X` for every complete history `X` and every
enlargement: the three clauses `h1`--`h3` of the face-level argument of
`InterfaceContactToggleLocality`.  The proof is the one of the source.

* `h1` and `h2` (`interfaceHistory_interface_owner`, `interfaceGroupSurface_owner`): both `X` and the
  surface of a group are independent insertions of isolated group histories
  (`interfaceBudgetComposeDecompose_history`); at a cube whose vertical column is owned by an atom
  `G` (the reference face of the column lies in the footprint of `G`) both agree with the interface
  of `G`, and otherwise both are the reference (`interfaceCompose_interface_eq_of_owner`,
  `interfaceCompose_interface_eq_of_no_owner`).
* `h3` (`interfaceAtoms_no_adjacent_changes`): two atoms of different expanded components have
  disjoint expanded patterns; the expanded footprint contains the projection of every cube changed
  by the isolated history (`interfaceExpandedFootprint_covers_changes`), and two bond-adjacent cubes
  share the projected plaquette of the bond; a shared elementary triangle forces a shared lozenge of
  the reference tiling.

Consequently the contact toggle identity holds unconditionally
(`interfaceContactToggleIdentity'`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical symmDiff
noncomputable section

section Atoms

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- The isolated base components (atoms) of a complete history over the full reference patch. -/
def interfaceHistoryAtoms (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :=
  (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) X
    (interfacePositiveBudget_historyFootprintsInReference X)).1

/-- The atoms of a regrouped group are atoms of the history. -/
theorem interfaceHistoryGroups_atoms_subset
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (g : Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))
    (hg : g ∈ interfaceHistoryGroups enlarge X) : g.biUnion id ⊆ interfaceHistoryAtoms X := by
  rw [← interfacePerturbedRegroupedComponents_flatten (interfaceHistoryAtoms X) enlarge]
  intro G hG
  obtain ⟨B, hB, hGB⟩ := Finset.mem_biUnion.mp hG
  exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_biUnion.mpr ⟨g, hg, hB⟩, hGB⟩

/-- Every atom of a history lies in a regrouped group. -/
theorem interfaceHistoryAtoms_mem_group
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) (hG : G ∈ interfaceHistoryAtoms X) :
    ∃ g ∈ interfaceHistoryGroups enlarge X, G ∈ g.biUnion id := by
  rw [← interfacePerturbedRegroupedComponents_flatten (interfaceHistoryAtoms X) enlarge] at hG
  obtain ⟨B, hB, hGB⟩ := Finset.mem_biUnion.mp hG
  obtain ⟨g, hg, hBg⟩ := Finset.mem_biUnion.mp hB
  exact ⟨g, hg, Finset.mem_biUnion.mpr ⟨B, hBg, hGB⟩⟩

/-- The surface of a regrouped group is the interface of the insertion of its atoms over the
reference patch, a sub-collection of the atoms of the history. -/
theorem interfaceGroupSurface_eq_compose
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (g : Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))
    (hg : g ∈ interfaceHistoryGroups enlarge X) :
    ∃ S' : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ),
      S'.1 = g.biUnion id ∧
      ∀ c, (interfaceGroupSurface g).1 c =
        (interfaceBudgetComposeHistory (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S').interface c := by
  have hsub := interfaceHistoryGroups_atoms_subset enlarge X g hg
  have hD := (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) X
    (interfacePositiveBudget_historyFootprintsInReference X)).2
  have hcond :
      (∀ G ∈ g.biUnion id, interfaceBudgetComponentProjectedFootprint G ⊆
        ((interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ : Finset _) : Set _)) ∧
      (∀ G ∈ g.biUnion id, ∀ H ∈ g.biUnion id, G ≠ H →
        Disjoint (interfaceBudgetComponentProjectedFootprint G)
          (interfaceBudgetComponentProjectedFootprint H)) :=
    ⟨fun G hG => hD.1 G (hsub hG), fun G hG H hH hne => hD.2 G (hsub hG) H (hsub hH) hne⟩
  refine ⟨⟨g.biUnion id, hcond⟩, rfl, fun c => ?_⟩
  unfold interfaceGroupSurface
  simp only [eq_true hcond, dite_true]
  rfl

/-- Atoms of two distinct regrouped groups have disjoint expanded patterns: the groups are unions
of distinct expanded components. -/
theorem interfaceHistoryGroups_pattern_disjoint
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (g g' : Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))
    (hg : g ∈ interfaceHistoryGroups enlarge X) (hg' : g' ∈ interfaceHistoryGroups enlarge X)
    (hne : g ≠ g') (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) (hG : G ∈ g.biUnion id)
    (G' : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) (hG' : G' ∈ g'.biUnion id) :
    Disjoint (interfacePerturbedExpandedPattern G) (interfacePerturbedExpandedPattern G') := by
  let Q := interfacePerturbedExpandedPattern (φ := φ) (hφ := hφ)
  let base := mixedComponents Q (interfaceHistoryAtoms X)
  have hpart1 := mixedComponents_isOverlapPartition Q (interfaceHistoryAtoms X)
  have hpart2 := mixedComponents_isOverlapPartition enlarge base
  have hgsub : ∀ k ∈ interfaceHistoryGroups enlarge X, k ⊆ base := by
    intro k hk
    have hk' : k ∈ mixedComponents enlarge base := hk
    obtain ⟨K, rfl⟩ := (mem_mixedComponents enlarge _ k).mp hk'
    exact mixedComponent_subset enlarge _ K
  obtain ⟨B, hB, hGB⟩ := Finset.mem_biUnion.mp hG
  obtain ⟨B', hB', hGB'⟩ := Finset.mem_biUnion.mp hG'
  have hBB' : B ≠ B' := (hpart2.2.2 hg hg' hne B hB B' hB').1
  exact (hpart1.2.2 (hgsub g hg hB) (hgsub g' hg' hB') hBB' G hGB G' hGB').2

/-- The history is the insertion of its atoms (`interfaceBudgetComposeDecompose_history`). -/
theorem interfaceHistory_interface_eq_compose (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (c : Cube) :
    (interfaceBudgetComposeHistory (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
      (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) X
        (interfacePositiveBudget_historyFootprintsInReference X))).interface c = X.interface c :=
  congrArg (fun Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ => Y.interface c)
    (interfaceBudgetComposeDecompose_history _ X
      (interfacePositiveBudget_historyFootprintsInReference X))

/-- At a cube whose column is owned by an atom of the history, the interface of the history is the
interface of that atom. -/
theorem interfaceHistory_interface_eq_of_owner (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) (hG : G ∈ interfaceHistoryAtoms X)
    (c : Cube) (hown : InterfaceAtomOwns G (axisPlanePoint 2 c)) :
    X.interface c = G.history.interface c := by
  rw [← interfaceHistory_interface_eq_compose X c]
  exact interfaceCompose_interface_eq_of_owner _ _ G hG c hown

/-- If no atom of the history owns the column of a cube, the interface is the reference there. -/
theorem interfaceHistory_interface_eq_of_no_owner (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (c : Cube) (hno : ∀ G ∈ interfaceHistoryAtoms X, ¬ InterfaceAtomOwns G (axisPlanePoint 2 c)) :
    X.interface c = φ.1 c := by
  rw [← interfaceHistory_interface_eq_compose X c]
  exact interfaceCompose_interface_eq_of_no_owner _ _ c hno

/-- Owner dichotomy for a regrouped group: its surface is the insertion of its atoms. If an atom of
the group owns the column of `c`, both the surface of the group and the interface of the history
equal the interface of that atom at `c`; otherwise the surface of the group is the reference. -/
theorem interfaceGroupSurface_owner
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (g : Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))
    (hg : g ∈ interfaceHistoryGroups enlarge X) (c : Cube) :
    (∃ G ∈ g.biUnion id, InterfaceAtomOwns G (axisPlanePoint 2 c) ∧
        (interfaceGroupSurface g).1 c = G.history.interface c ∧
        X.interface c = G.history.interface c) ∨
    ((interfaceGroupSurface g).1 c = φ.1 c ∧
      ∀ G ∈ g.biUnion id, ¬ InterfaceAtomOwns G (axisPlanePoint 2 c)) := by
  obtain ⟨S', hS', hsurf⟩ := interfaceGroupSurface_eq_compose enlarge X g hg
  have hsub := interfaceHistoryGroups_atoms_subset enlarge X g hg
  by_cases h : ∃ G ∈ g.biUnion id, InterfaceAtomOwns G (axisPlanePoint 2 c)
  · obtain ⟨G, hG, hown⟩ := h
    left
    refine ⟨G, hG, hown, ?_, interfaceHistory_interface_eq_of_owner X G (hsub hG) c hown⟩
    rw [hsurf c]
    exact interfaceCompose_interface_eq_of_owner _ S' G (hS' ▸ hG) c hown
  · right
    push Not at h
    refine ⟨?_, h⟩
    rw [hsurf c]
    exact interfaceCompose_interface_eq_of_no_owner _ S' c (fun G hG => h G (hS' ▸ hG))

/-- The reconstruction of an atom from its own base component is its history: the interface
restricted to the single component of the atom is the interface of the atom. -/
theorem interfaceRestrictedInterface_atom (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRestrictedInterface G.history (fun D => D = G.component) =
      G.history.interface := by
  let X := G.history
  let keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop :=
    fun D => D = G.component
  have hmem : ∀ d : InterfaceBaseObject X.lower X.verticalDefects,
      (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d =
        G.component :=
    fun d => (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (G.everyMemberBelongs d)
  have hOut : interfaceRetainedOuterDefects X.lower X.verticalDefects keep =
      X.lower.outerDefects := by
    unfold interfaceRetainedOuterDefects
    apply Finset.filter_true_of_mem
    intro a ha
    exact ⟨ha, hmem _⟩
  have hIn : interfaceRetainedInnerDefects X.lower X.verticalDefects keep =
      X.lower.innerDefects := by
    unfold interfaceRetainedInnerDefects
    apply Finset.filter_true_of_mem
    intro a ha
    exact ⟨ha, hmem _⟩
  have hVert : interfaceRetainedVerticalDefects X keep = X.verticalDefects := by
    unfold interfaceRetainedVerticalDefects
    apply Finset.filter_true_of_mem
    intro a ha
    exact ⟨ha, hmem _⟩
  have hInt : interfaceRestrictedIntermediate X.lower X.verticalDefects keep =
      X.lower.intermediate := by
    unfold interfaceRestrictedIntermediate
    rw [X.lower.intermediateIsPatch]
    congr 1
  have hOutput : interfaceRestrictedOutput X.lower X.verticalDefects keep =
      X.lower.finalSurface := by
    unfold interfaceRestrictedOutput
    rw [hInt]
    funext c
    rw [rebaseAxisDefectPatch_eq_of_reference_eq _ _ _ _ rfl, X.lower.finalIsPatch]
    congr 1
  unfold interfaceRestrictedInterface
  rw [hOutput]
  funext c
  rw [rebaseAxisDefectPatch_eq_of_reference_eq _ _ _ _ rfl, X.interfaceIsPatch]
  congr 1

end Atoms

section Adjacency

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- A cube changed by the isolated history of an atom has its projection covered by the expanded
footprint of that atom (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem interfaceAtom_changedCube_projection (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (c : Cube) (hc : G.history.interface c ≠ φ.1 c) :
    (cubeProjectionTriangles c : Set HexVertex) ⊆
      projectedFootprintTriangleSupport (interfaceExpandedFootprint G.history G.component) := by
  intro v hv
  have hcov := interfaceExpandedFootprint_covers_changes G.history G.component
  apply hcov
  refine Or.inr ⟨c, ?_, hv⟩
  change interfaceRestrictedInterface G.history (fun D => D = G.component) c ≠ φ.1 c
  rwa [interfaceRestrictedInterface_atom]

/-- The projected plaquette of a bond belongs to the projection of its first endpoint cube. -/
theorem interfaceBond_mem_cubeProjection_left (β : Bond) :
    (plaquetteEdge β.1 β.2).1 ∈ cubeProjectionTriangles β.1 := by
  unfold cubeProjectionTriangles
  refine Finset.mem_biUnion.mpr ⟨(β.2, true), Finset.mem_univ _, ?_⟩
  simp [cubeBoundaryBond, projectedPlaquetteTriangles]

/-- The projected plaquette of a bond belongs to the projection of its second endpoint cube. -/
theorem interfaceBond_mem_cubeProjection_right (β : Bond) :
    (plaquetteEdge β.1 β.2).1 ∈ cubeProjectionTriangles (β.1 + TiltedIsing.unitVec β.2) := by
  unfold cubeProjectionTriangles
  refine Finset.mem_biUnion.mpr ⟨(β.2, false), Finset.mem_univ _, ?_⟩
  simp [cubeBoundaryBond, projectedPlaquetteTriangles]

/-- **Atoms of different expanded components change no pair of bond-adjacent cubes.** If the
expanded patterns of two atoms are disjoint, then a cube changed by the first atom is never the
first endpoint of a bond whose second endpoint is changed by the second atom: the two cubes share
the projected plaquette of the bond, a shared elementary triangle lies in a common lozenge of the
reference tiling, and that lozenge would lie in both expanded footprints. -/
theorem interfaceAtoms_no_adjacent_changes {G G' : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ}
    (hdisj : Disjoint (interfacePerturbedExpandedPattern G) (interfacePerturbedExpandedPattern G'))
    (β : Bond) (h1 : G.history.interface β.1 ≠ φ.1 β.1)
    (h2 : G'.history.interface (β.1 + TiltedIsing.unitVec β.2) ≠
      φ.1 (β.1 + TiltedIsing.unitVec β.2)) : False := by
  have hT1 := interfaceAtom_changedCube_projection G _ h1 (interfaceBond_mem_cubeProjection_left β)
  have hT2 := interfaceAtom_changedCube_projection G' _ h2
    (interfaceBond_mem_cubeProjection_right β)
  have hQ : Disjoint (interfaceExpandedFootprint G.history G.component)
      (interfaceExpandedFootprint G'.history G'.component) := by
    rw [Set.disjoint_left]
    intro q hq hq'
    have e1 : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        interfacePerturbedExpandedPattern G := by
      rw [interfacePerturbedExpandedPattern, Set.Finite.mem_toFinset]
      exact ⟨q, hq, rfl⟩
    have e2 : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        interfacePerturbedExpandedPattern G' := by
      rw [interfacePerturbedExpandedPattern, Set.Finite.mem_toFinset]
      exact ⟨q, hq', rfl⟩
    exact Finset.disjoint_left.mp hdisj e1 e2
  have hT := referenceFootprints_triangleSupport_disjoint φ hφ _ _
    (interfaceExpandedFootprint_subset_reference _ _)
    (interfaceExpandedFootprint_subset_reference _ _) hQ
  exact (Set.disjoint_left.mp hT) hT1 hT2

end Adjacency

section Locality

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- **Cube-level locality of the regrouped groups.** For every complete history `X` and every
enlargement, the clauses `h1`--`h3` of `InterfaceGroupCubeLocality` hold: `X` agrees with the
reference off the changes of the groups, with the surface of a group on the cubes changed by that
group, and cubes changed by distinct groups are never bond-adjacent. -/
theorem interfaceGroupCubeLocality
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    InterfaceGroupCubeLocality enlarge X := by
  refine ⟨?_, ?_, ?_⟩
  · -- h1
    intro c hall
    by_cases hown : ∃ G ∈ interfaceHistoryAtoms X, InterfaceAtomOwns G (axisPlanePoint 2 c)
    · obtain ⟨G, hG, hGown⟩ := hown
      obtain ⟨g, hg, hGg⟩ := interfaceHistoryAtoms_mem_group enlarge X G hG
      rcases interfaceGroupSurface_owner enlarge X g hg c with
        ⟨G', -, -, hs', hX'⟩ | ⟨-, hno⟩
      · rw [hX', ← hs']
        exact hall g hg
      · exact (hno G hGg hGown).elim
    · push Not at hown
      exact interfaceHistory_interface_eq_of_no_owner X c hown
  · -- h2
    intro g hg c hne
    rcases interfaceGroupSurface_owner enlarge X g hg c with
      ⟨G, -, -, hs, hX⟩ | ⟨hsφ, -⟩
    · rw [hX, ← hs]
    · exact (hne hsφ).elim
  · -- h3
    intro g hg g' hg' hne β ⟨h1, h2⟩
    rcases interfaceGroupSurface_owner enlarge X g hg β.1 with
      ⟨G, hG, -, hs, -⟩ | ⟨hsφ, -⟩
    · rcases interfaceGroupSurface_owner enlarge X g' hg' (β.1 + TiltedIsing.unitVec β.2) with
        ⟨G', hG', -, hs', -⟩ | ⟨hsφ', -⟩
      · exact interfaceAtoms_no_adjacent_changes
          (interfaceHistoryGroups_pattern_disjoint enlarge X g g' hg hg' hne G hG G' hG') β
          (hs ▸ h1) (hs' ▸ h2)
      · exact h2 hsφ'
    · exact h1 hsφ

end Locality

section Weights

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
  (hM : M ∈ gammaCompatible n Θ₁ Θ₂)

/-- **The contact toggle identity** (§4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]), unconditionally: the
physical contact faces of every complete history are the reference contact faces toggled by the
changes `interfaceGroupContactChange'` of its regrouped groups. -/
theorem interfaceContactToggleIdentity'
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    InterfaceContactToggleIdentity' U hn M hM enlarge :=
  interfaceContactToggleIdentity'_of_cubeLocality U hn M hM enlarge
    (interfaceGroupCubeLocality enlarge)

/-- Generic-`change` copy of `interfacePerturbedCompleteHistoryWeight_eq_of_toggle`: under the
corrected toggle identity, the complete-history weight is the relative Boltzmann weight of the
toggled reference with the summed group energies. -/
theorem interfacePerturbedCompleteHistoryWeight_eq_of_toggle' (β : ℝ)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (htog : InterfaceContactToggleIdentity' U hn M hM enlarge)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfacePerturbedCompleteHistoryWeight U β hn M hM keep X =
      ENNReal.ofReal (interfacePerturbedRelativeHistoryWeight U β
        (interfacePhysicalContactWorld U hn M) keep
        (interfacePerturbedToggleFaces U.family (interfacePhysicalContactWorld U hn M)
          (interfacePhysicalContactFaces U hn M hM φ) (interfaceGroupContactChange' U hn M hM)
          (interfaceHistoryGroups enlarge X))
        (interfacePhysicalContactFaces U hn M hM φ)
        (∑ g ∈ interfaceHistoryGroups enlarge X, interfacePerturbedGroupEnergy g)) := by
  unfold interfacePerturbedCompleteHistoryWeight
  rw [htog X, interfaceHistory_excess_eq_groupEnergy_sum enlarge X]

/-- Generic-`change` copy of `interfacePerturbedCompleteHistoryWeight_finite_eq_marked_sum_of_toggle`:
with the labels restricted to a finite list `J`, the complete-history weight is a positive constant
times the sum over label subsets of the marked weights of the regrouped groups, with group changes
`interfaceGroupContactChange'`. -/
theorem interfacePerturbedCompleteHistoryWeight_finite_eq_marked_sum_of_toggle' (β : ℝ)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (J : Finset (U.family.Label (interfacePhysicalContactWorld U hn M)))
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (htog : InterfaceContactToggleIdentity' U hn M hM enlarge)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfacePerturbedCompleteHistoryWeight U β hn M hM
        (interfaceFiniteKeep U.family (interfacePhysicalContactWorld U hn M) keep J) X =
      ENNReal.ofReal
        (((∏ x ∈ interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J,
              Real.exp (min (contactActivity U.family β (interfacePhysicalContactWorld U hn M) x) 0)) /
            Real.exp (∑ x ∈ interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M)
                keep J, contactActivity U.family β (interfacePhysicalContactWorld U hn M) x *
              contactIndicator U.family (interfacePhysicalContactWorld U hn M) x
                (interfacePhysicalContactFaces U hn M hM φ))) *
          ∑ Mk ∈ (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M)
              keep J).powerset,
            interfacePerturbedMarkedStateWeight U.family (interfacePhysicalContactWorld U hn M)
              (interfaceGroupContactChange' U hn M hM) β (interfacePhysicalContactFaces U hn M hM φ)
              interfacePerturbedGroupEnergy (interfaceHistoryGroups enlarge X, Mk)) := by
  rw [interfacePerturbedCompleteHistoryWeight_eq_of_toggle' U hn M hM β _ enlarge htog X]
  unfold interfacePerturbedRelativeHistoryWeight
  rw [interfacePerturbedRelativeHistoryWeight_finite_eq_marked_sum]
  rfl

/-- The complete-history weight in terms of the regrouped groups, unconditionally. -/
theorem interfacePerturbedCompleteHistoryWeight_eq (β : ℝ)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfacePerturbedCompleteHistoryWeight U β hn M hM keep X =
      ENNReal.ofReal (interfacePerturbedRelativeHistoryWeight U β
        (interfacePhysicalContactWorld U hn M) keep
        (interfacePerturbedToggleFaces U.family (interfacePhysicalContactWorld U hn M)
          (interfacePhysicalContactFaces U hn M hM φ) (interfaceGroupContactChange' U hn M hM)
          (interfaceHistoryGroups enlarge X))
        (interfacePhysicalContactFaces U hn M hM φ)
        (∑ g ∈ interfaceHistoryGroups enlarge X, interfacePerturbedGroupEnergy g)) :=
  interfacePerturbedCompleteHistoryWeight_eq_of_toggle' U hn M hM β keep enlarge
    (interfaceContactToggleIdentity' U hn M hM enlarge) X

/-- The finite marked-sum form of the complete-history weight, unconditionally. -/
theorem interfacePerturbedCompleteHistoryWeight_finite_eq_marked_sum (β : ℝ)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (J : Finset (U.family.Label (interfacePhysicalContactWorld U hn M)))
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfacePerturbedCompleteHistoryWeight U β hn M hM
        (interfaceFiniteKeep U.family (interfacePhysicalContactWorld U hn M) keep J) X =
      ENNReal.ofReal
        (((∏ x ∈ interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M) keep J,
              Real.exp (min (contactActivity U.family β (interfacePhysicalContactWorld U hn M) x) 0)) /
            Real.exp (∑ x ∈ interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M)
                keep J, contactActivity U.family β (interfacePhysicalContactWorld U hn M) x *
              contactIndicator U.family (interfacePhysicalContactWorld U hn M) x
                (interfacePhysicalContactFaces U hn M hM φ))) *
          ∑ Mk ∈ (interfaceFiniteLabels U.family (interfacePhysicalContactWorld U hn M)
              keep J).powerset,
            interfacePerturbedMarkedStateWeight U.family (interfacePhysicalContactWorld U hn M)
              (interfaceGroupContactChange' U hn M hM) β (interfacePhysicalContactFaces U hn M hM φ)
              interfacePerturbedGroupEnergy (interfaceHistoryGroups enlarge X, Mk)) :=
  interfacePerturbedCompleteHistoryWeight_finite_eq_marked_sum_of_toggle' U hn M hM β keep J
    enlarge (interfaceContactToggleIdentity' U hn M hM enlarge) X

end Weights

end
end TiltedIsing.Impl.Interface

/-!
## Statement — cube-level locality of the regrouped groups and the contact toggle identity

* `interfaceGroupCubeLocality enlarge X : InterfaceGroupCubeLocality enlarge X` (PROVEN, for every
  enlargement `enlarge` and every complete history `X`; axioms `[propext, Classical.choice,
  Quot.sound]`). The three clauses (`InterfaceContactToggleLocality`): `X.interface` equals the
  reference `φ` at every cube that no regrouped group changes; equals the surface of a group
  (`interfaceGroupSurface`, the interface of the insertion of the atoms of the group over the
  reference patch) at every cube that group changes; and a cube changed by one group is never the
  first endpoint of a bond whose second endpoint is changed by a different group. Proof: owner
  dichotomy (`interfaceHistory_interface_eq_of_owner`, `interfaceGroupSurface_owner`, both from
  `interfaceCompose_interface_eq_of_owner/_of_no_owner` and the round trip
  `interfaceBudgetComposeDecompose_history`) for the first two clauses; for the third,
  `interfaceHistoryGroups_pattern_disjoint` (distinct groups consist of distinct expanded components,
  `mixedComponents_isOverlapPartition`), `interfaceAtom_changedCube_projection`
  (`interfaceExpandedFootprint_covers_changes`, §3.3.6 [`sec:interface-perturbed-projected-history`], via
  `interfaceRestrictedInterface_atom`), `interfaceBond_mem_cubeProjection_left/_right` (two
  bond-adjacent cubes share the projected plaquette of the bond), and
  `referenceFootprints_triangleSupport_disjoint` (a shared elementary triangle forces a shared
  lozenge of the reference tiling). No hypothesis on `enlarge` is needed: groups are unions of
  expanded components, whatever the enlargement.
* `interfaceContactToggleIdentity' U hn M hM enlarge : InterfaceContactToggleIdentity' U hn M hM
  enlarge` (PROVEN, unconditional): the physical contact faces of every complete history are the
  reference contact faces toggled by `interfaceGroupContactChange'` of its regrouped groups
  (§4 [`sec:model-grassmann`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). It is `interfaceContactToggleIdentity'_of_cubeLocality` applied to
  `interfaceGroupCubeLocality`.
* `interfacePerturbedCompleteHistoryWeight_eq_of_toggle'`,
  `interfacePerturbedCompleteHistoryWeight_finite_eq_marked_sum_of_toggle'` (PROVEN under the
  corrected toggle identity; generic-`change` copies of the two `..._of_toggle` results of
  `InterfacePerturbedConcreteCarrier`, stated with `interfaceGroupContactChange'` and
  `InterfaceContactToggleIdentity'`), and their unconditional forms
  `interfacePerturbedCompleteHistoryWeight_eq` and
  `interfacePerturbedCompleteHistoryWeight_finite_eq_marked_sum` (PROVEN).
  The old union-over-atoms change `interfaceGroupContactChange` must not be used with the toggle
  identity (counterexample: both neighbors flipped with equal reference spins).
-/
