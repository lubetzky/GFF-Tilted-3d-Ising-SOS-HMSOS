-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ExpandedFootprintCoverage
public import TiltedIsing.Impl.Interface.ExpandedFootprintConnectedness
public import TiltedIsing.Impl.Interface.IsolatedProjectionSize
public import TiltedIsing.Impl.Interface.InterfaceComponentsParent
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetEquiv
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetParent
import TiltedIsing.Impl.Interface.ExpandedFootprintClosureCount

/-! # Expanded-footprint clauses for perturbed interface histories

This module assembles the exact projected-excess estimate, old connected core, coverage,
data-level determination, selected-combination cube ownership, overlap regrouping, and its positive
budget. The full attachment proof showing every added projection connects to the old core is not part of
this module, so these clauses are not by themselves the source proposition (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Nearest-neighbor cubes share one of the six boundary plaquettes. -/
def interfaceCubeFaceAdjacent (c d : Cube) : Prop :=
  ∃ i : Fin 3, d = c + TiltedIsing.unitVec i ∨ c = d + TiltedIsing.unitVec i

private theorem interfaceProjectedPlaquetteTriangles_subset_cubeProjectionTriangles
    (c : Cube) (face : Fin 3 × Bool) :
    projectedPlaquetteTriangles (cubeBoundaryBond c face) ⊆ cubeProjectionTriangles c := by
  intro v hv
  simp only [cubeProjectionTriangles, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨face, hv⟩

/-- A face-adjacent cube pair has a projected triangle in common. -/
theorem interfaceCubeFaceAdjacent_commonProjectedTriangle {c d : Cube}
    (hcd : interfaceCubeFaceAdjacent c d) :
    ∃ v : HexVertex, v ∈ cubeProjectionTriangles c ∧ v ∈ cubeProjectionTriangles d := by
  obtain ⟨i, hd | hc⟩ := hcd
  · subst d
    let v := (plaquetteEdge c i).1
    have hv : v ∈ projectedPlaquetteTriangles (c, i) := by
      simp [v, projectedPlaquetteTriangles]
    have hleft : projectedPlaquetteTriangles (c, i) ⊆ cubeProjectionTriangles c := by
      simpa [cubeBoundaryBond] using
        interfaceProjectedPlaquetteTriangles_subset_cubeProjectionTriangles c (i, true)
    have hright : projectedPlaquetteTriangles (c, i) ⊆
        cubeProjectionTriangles (c + TiltedIsing.unitVec i) := by
      have h := interfaceProjectedPlaquetteTriangles_subset_cubeProjectionTriangles
        (c + TiltedIsing.unitVec i) (i, false)
      have hb : cubeBoundaryBond (c + TiltedIsing.unitVec i) (i, false) = (c, i) := by
        simp [cubeBoundaryBond]
      simpa [hb] using h
    exact ⟨v, hleft hv, hright hv⟩
  · subst c
    let v := (plaquetteEdge d i).1
    have hv : v ∈ projectedPlaquetteTriangles (d, i) := by
      simp [v, projectedPlaquetteTriangles]
    have hleft : projectedPlaquetteTriangles (d, i) ⊆ cubeProjectionTriangles d := by
      simpa [cubeBoundaryBond] using
        interfaceProjectedPlaquetteTriangles_subset_cubeProjectionTriangles d (i, true)
    have hright : projectedPlaquetteTriangles (d, i) ⊆
        cubeProjectionTriangles (d + TiltedIsing.unitVec i) := by
      have h := interfaceProjectedPlaquetteTriangles_subset_cubeProjectionTriangles
        (d + TiltedIsing.unitVec i) (i, false)
      have hb : cubeBoundaryBond (d + TiltedIsing.unitVec i) (i, false) = (d, i) := by
        simp [cubeBoundaryBond]
      simpa [hb] using h
    exact ⟨v, hright hv, hleft hv⟩

/-- Package the three compiled geometric consequences that are available for each isolated base
component. The first conjunct is the exact `3 E_C` projection-size estimate; the latter two give
coverage and connectedness of the old core. -/
theorem interfacePerturbedExpandedFootprint_availableGeometricSteps
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
    let E := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2
    let W := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' P
    (((quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        interfaceIsolatedChangedTriangles X C) \ interfaceQuotientPatternTriangles W).ncard : ℝ) ≤
        3 * E ∧
      (((quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          interfaceExpandedFootprint X C) \ W).ncard : ℝ) ≤ 3 * E ∧
      (let keep := fun D => D = C
       projectCubeSet
          {c | interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
        projectCubeSet
          {c | interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
        projectCubeSet {c | interfaceRestrictedInterface X keep c ≠ φ.1 c} ⊆
          projectedFootprintTriangleSupport (interfaceExpandedFootprint X C)) ∧
      ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce W).Connected ∧
        W ⊆ quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
          interfaceExpandedFootprint X C := by
  have hsize := interfaceExpandedFootprint_projectionSizeBound X C
  refine ⟨?_, ?_⟩
  · simpa only [] using hsize.1
  · refine ⟨?_, ?_⟩
    · simpa only [] using hsize.2
    · refine ⟨?_, ?_⟩
      · simpa only [] using interfaceExpandedFootprint_covers_changes X C
      · simpa only [] using interfaceExpandedFootprint_connectedCore X C

/-- The physical quotient image of an isolated expanded footprint. The source defines each
expanded pattern on the finite physical quotient (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
def interfaceExpandedFootprintProjected
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
    interfaceExpandedFootprint X C

/-- The source pattern is a deterministic function of its reference pattern, its three isolated
stage configurations, and the reference tiling closure (§3.3.6 [`sec:interface-perturbed-projected-history`]). This data-level
definition makes the locality content of `Q_C` explicit. -/
def interfaceExpandedFootprintFromData (reference : Cube → Bool)
    (P : Set OrientedReferenceFace) (H S I : Cube → Bool) : Set OrientedReferenceFace :=
  interfaceReferenceTilingClosure reference
    (projectedFootprintTriangleSupport P ∪
      projectCubeSet {c | H c ≠ reference c} ∪
      projectCubeSet {c | S c ≠ reference c} ∪
      projectCubeSet {c | I c ≠ reference c})

/-- The isolated expanded pattern is exactly the data-level construction; no state outside the
base footprint and its three retained defects enters its definition (§3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem interfaceExpandedFootprint_eq_fromData
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceExpandedFootprint X C = interfaceExpandedFootprintFromData φ.1
      (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
      (interfaceRestrictedIntermediate X.lower X.verticalDefects (fun D => D = C))
      (interfaceRestrictedOutput X.lower X.verticalDefects (fun D => D = C))
      (interfaceRestrictedInterface X (fun D => D = C)) := rfl

/-- Equal reference, base pattern, and isolated defect configurations determine the same
expanded pattern. This is the extensional form of `#determination-by-pattern`
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfacePerturbedExpandedFootprint_determinedByPattern
    (X Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (D : (interfaceBaseOverlapGraph Y.lower Y.verticalDefects).ConnectedComponent)
    (hP : (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 =
      (interfaceBaseFootprintComponents Y.lower Y.verticalDefects D).1)
    (hH : interfaceRestrictedIntermediate X.lower X.verticalDefects (fun E => E = C) =
      interfaceRestrictedIntermediate Y.lower Y.verticalDefects (fun E => E = D))
    (hS : interfaceRestrictedOutput X.lower X.verticalDefects (fun E => E = C) =
      interfaceRestrictedOutput Y.lower Y.verticalDefects (fun E => E = D))
    (hI : interfaceRestrictedInterface X (fun E => E = C) =
      interfaceRestrictedInterface Y (fun E => E = D)) :
    interfaceExpandedFootprint X C = interfaceExpandedFootprint Y D := by
  rw [interfaceExpandedFootprint_eq_fromData, interfaceExpandedFootprint_eq_fromData,
    hP, hH, hS, hI]

/-- A changed cube in a selected lower intermediate state belongs to one base group, and the
isolated reconstruction of that group has the same changed spin there. The column-component
lemma forces every outer defect changing the same physical column into that group
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedFootprint_isolatedIntermediate_retainsChangedSpin
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (c : Cube)
    (hchange : interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c) :
    ∃ C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent,
      keep C ∧ interfaceRestrictedIntermediate X.lower X.verticalDefects (fun D => D = C) c ≠
        φ.1 c := by
  classical
  change combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
      (interfaceRetainedOuterDefects X.lower X.verticalDefects keep)
      (interfaceRetainedOuterDefects_separated X.lower X.verticalDefects keep) c ≠ φ.1 c
    at hchange
  obtain ⟨a, ha, hac⟩ := patch_changed_spin_member
    (interfaceRetainedOuterDefects X.lower X.verticalDefects keep)
    (interfaceRetainedOuterDefects_separated X.lower X.verticalDefects keep) c hchange
  let z : Square := (c.1, c.2.1)
  let d : HistoryDefect X.lower := Sum.inl ⟨a, (Finset.mem_filter.mp ha).1⟩
  have hdchange : historyDefectChangesColumn X.lower z d := by
    change ∃ k : ℤ, a.configuration (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)
    exact ⟨c.2.2, hac⟩
  have hfullChange : X.lower.intermediate c ≠ φ.1 c := by
    rw [X.lower.intermediateIsPatch]
    exact patch_changed_spin_of_member X.lower.outerDefects X.lower.outerSeparated
      a (Finset.mem_filter.mp ha).1 c hac
  obtain ⟨K, hK, -⟩ := sosColumnComponent X.lower z
    (Or.inl ⟨c.2.2, by simpa [z] using hfullChange⟩)
  let C := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
    (Sum.inl K)
  have howner (e : HistoryDefect X.lower)
      (he : historyDefectChangesColumn X.lower z e) :
      (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
        (interfaceLowerBaseObject X.lower X.verticalDefects e) = C := by
    have heK := hK.2 e he
    have heq : (historyOverlapGraph X.lower).connectedComponentMk e = K :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff K e).mp heK
    dsimp [interfaceLowerBaseObject, C]
    rw [heq]
  have hkeepC : keep C := by
    rcases (Finset.mem_filter.mp ha).2 with ⟨ha0, hka⟩
    have hownerD := howner d hdchange
    change keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects d)) at hka
    rw [hownerD] at hka
    exact hka
  have hcurrentKeep : ∀ e ∈ X.lower.outerDefects,
      e.configuration c ≠ φ.1 c →
      e ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects keep := by
    intro e he hne
    let d' : HistoryDefect X.lower := Sum.inl ⟨e, he⟩
    have hd' : historyDefectChangesColumn X.lower z d' := by
      change ∃ k : ℤ, e.configuration (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)
      exact ⟨c.2.2, hne⟩
    apply Finset.mem_filter.mpr
    refine ⟨he, ⟨he, ?_⟩⟩
    change keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects d'))
    rw [howner d' hd']
    exact hkeepC
  have hisolatedKeep : ∀ e ∈ X.lower.outerDefects,
      e.configuration c ≠ φ.1 c →
      e ∈ interfaceRetainedOuterDefects X.lower X.verticalDefects (fun D => D = C) := by
    intro e he hne
    let d' : HistoryDefect X.lower := Sum.inl ⟨e, he⟩
    have hd' : historyDefectChangesColumn X.lower z d' := by
      change ∃ k : ℤ, e.configuration (z.1, z.2, k) ≠ φ.1 (z.1, z.2, k)
      exact ⟨c.2.2, hne⟩
    apply Finset.mem_filter.mpr
    refine ⟨he, ⟨he, ?_⟩⟩
    change (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects d') = C
    exact howner d' hd'
  have hcurrentPatch := combineAxisDefectSubfamily_eq_of_changesRetained
    X.lower.outerDefects (interfaceRetainedOuterDefects X.lower X.verticalDefects keep)
    X.lower.outerSeparated
    (interfaceRetainedOuterDefects_separated X.lower X.verticalDefects keep)
    (Finset.filter_subset _ _) c hcurrentKeep
  have hisolatedPatch := combineAxisDefectSubfamily_eq_of_changesRetained
    X.lower.outerDefects (interfaceRetainedOuterDefects X.lower X.verticalDefects (fun D => D = C))
    X.lower.outerSeparated
    (interfaceRetainedOuterDefects_separated X.lower X.verticalDefects (fun D => D = C))
    (Finset.filter_subset _ _) c hisolatedKeep
  have hcurrent : interfaceRestrictedIntermediate X.lower X.verticalDefects keep c =
      X.lower.intermediate c := by
    change combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
      (interfaceRetainedOuterDefects X.lower X.verticalDefects keep)
      (interfaceRetainedOuterDefects_separated X.lower X.verticalDefects keep) c = _
    rw [X.lower.intermediateIsPatch]
    exact hcurrentPatch
  have hisolated : interfaceRestrictedIntermediate X.lower X.verticalDefects
      (fun D => D = C) c = X.lower.intermediate c := by
    change combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
      (interfaceRetainedOuterDefects X.lower X.verticalDefects (fun D => D = C))
      (interfaceRetainedOuterDefects_separated X.lower X.verticalDefects (fun D => D = C)) c = _
    rw [X.lower.intermediateIsPatch]
    exact hisolatedPatch
  refine ⟨C, hkeepC, ?_⟩
  intro hφc
  apply hchange
  exact hcurrent.trans (hisolated.symm.trans hφc)

/-- A changed cube in a selected lower output belongs to one base group, and the isolated
reconstruction of that group has the same final lower spin there. The proof transports the
selected history's changed-column face back through the deletion graph isomorphism; all original
defects changing that column share that face and hence the same lower component
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedFootprint_isolatedOutput_retainsChangedSpin
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (c : Cube)
    (hchange : interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c) :
    ∃ C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent,
      keep C ∧ interfaceRestrictedOutput X.lower X.verticalDefects (fun D => D = C) c ≠
        φ.1 c := by
  classical
  let keepLower := interfaceComponents_keepLower X keep
  let h' := sosSelectedTwoStepHistory X.lower keepLower
  let z : Square := (c.1, c.2.1)
  have hstate : h'.finalSurface c ≠ φ.1 c := by
    intro hφc
    apply hchange
    exact congrArg (fun σ : Cube → Bool => σ c)
      (interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keep) |>.trans hφc
  have hex : ∃ d : HistoryDefect h', historyDefectChangesColumn h' z d := by
    by_contra hnone
    have hno : ∀ d : HistoryDefect h', ¬ historyDefectChangesColumn h' z d := by
      intro d hd
      exact hnone ⟨d, hd⟩
    have hreference := interfaceComponents_historyFinal_eq_reference_of_noColumnChange h' z hno
    exact hstate (by simpa [z] using hreference c.2.2)
  obtain ⟨d, hd⟩ := hex
  let K := (historyOverlapGraph h').connectedComponentMk d
  have hqK : columnReferenceFace φ.1 z ∈ historyFootprint h' K :=
    historyAssignedFootprint_subset_component h' d
      (historyDefectChangesColumn_face_mem h' z d hd)
  let Csub := (interfaceComponents_lowerDeletion_componentEquiv X keep).symm K
  let C₀ := Csub.1
  let C := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
    (Sum.inl C₀)
  have hqOld : columnReferenceFace φ.1 z ∈ historyFootprint X.lower C₀ := by
    have hfoot := interfaceComponents_lowerDeletion_componentEquiv_footprint X keep Csub
    rw [show interfaceComponents_lowerDeletion_componentEquiv X keep Csub = K by
      dsimp [Csub]; exact Equiv.apply_symm_apply _ _] at hfoot
    exact hfoot.symm ▸ hqK
  have hkeepC : keep C := by
    change interfaceComponents_keepLower X keep C₀
    exact Csub.2
  have howner (e : HistoryDefect X.lower)
      (he : historyDefectChangesColumn X.lower z e) :
      (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
        (interfaceLowerBaseObject X.lower X.verticalDefects e) = C := by
    obtain ⟨e₀, he₀C, hq₀⟩ := Set.mem_iUnion₂.mp hqOld
    have hqe := historyDefectChangesColumn_face_mem X.lower z e he
    have hsame := history_same_component_of_common_face X.lower e₀ e
      (columnReferenceFace φ.1 z) hq₀ hqe
    have he₀ : (historyOverlapGraph X.lower).connectedComponentMk e₀ = C₀ :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C₀ e₀).mp he₀C
    have heC : (historyOverlapGraph X.lower).connectedComponentMk e = C₀ :=
      hsame.symm.trans he₀
    dsimp [interfaceLowerBaseObject, C]
    rw [heC]
  have hkeepLower : ∀ e : HistoryDefect X.lower,
      historyDefectChangesColumn X.lower z e →
        interfaceComponents_keepLower X keep
          ((historyOverlapGraph X.lower).connectedComponentMk e) := by
    intro e he
    change keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects e))
    rw [howner e he]
    exact hkeepC
  have hkeepLowerIso : ∀ e : HistoryDefect X.lower,
      historyDefectChangesColumn X.lower z e →
        interfaceComponents_keepLower X (fun D => D = C)
          ((historyOverlapGraph X.lower).connectedComponentMk e) := by
    intro e he
    change (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects e) = C
    exact howner e he
  have hcurrent : interfaceRestrictedOutput X.lower X.verticalDefects keep c =
      X.lower.finalSurface c := by
    calc
      interfaceRestrictedOutput X.lower X.verticalDefects keep c = h'.finalSurface c :=
        congrArg (fun σ : Cube → Bool => σ c)
          (interfaceComponents_restrictedOutput_eq_selectedHistoryFinal X keep)
      _ = sosSelectedFinal X.lower keepLower c :=
        congrArg (fun σ : Cube → Bool => σ c)
          (interfaceComponents_selectedHistoryFinal X.lower keepLower)
      _ = X.lower.finalSurface c :=
        (interfaceComponents_selectedFinal_eq_on_column X.lower keepLower z hkeepLower
          c.2.2).symm
  have hisolated : interfaceRestrictedOutput X.lower X.verticalDefects (fun D => D = C) c =
      X.lower.finalSurface c := by
    calc
      interfaceRestrictedOutput X.lower X.verticalDefects (fun D => D = C) c =
          sosSelectedFinal X.lower (interfaceComponents_keepLower X (fun D => D = C)) c := by
        rw [interfaceComponents_restrictedOutput_eq_selectedHistoryFinal]
        exact congrArg (fun σ : Cube → Bool => σ c)
          (interfaceComponents_selectedHistoryFinal X.lower
            (interfaceComponents_keepLower X (fun D => D = C)))
      _ = X.lower.finalSurface c :=
        (interfaceComponents_selectedFinal_eq_on_column X.lower
          (interfaceComponents_keepLower X (fun D => D = C)) z hkeepLowerIso
          c.2.2).symm
  refine ⟨C, hkeepC, ?_⟩
  intro hφc
  apply hchange
  exact hcurrent.trans (hisolated.symm.trans hφc)

/-- Combining selected base groups preserves componentwise ownership of every changed cube in the
three recomputed stages: its projected triangles already occur in the isolated expanded pattern
of one retained group. The lower stages use the column-component correspondence, and the third
stage uses retained-data preservation on the vertical defect support (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfacePerturbedExpandedFootprints_combinationPreservesChangedCubes
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (c : Cube)
    (hchange :
      interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c ∨
      interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c ∨
      interfaceRestrictedInterface X keep c ≠ φ.1 c) :
    ∃ C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent,
      keep C ∧ ∀ v ∈ cubeProjectionTriangles c,
        v ∈ projectedFootprintTriangleSupport (interfaceExpandedFootprint X C) := by
  classical
  rcases hchange with hH | hS | hI
  · obtain ⟨C, hkeep, hiso⟩ :=
      interfaceExpandedFootprint_isolatedIntermediate_retainsChangedSpin X keep c hH
    refine ⟨C, hkeep, ?_⟩
    intro v hv
    apply interfaceExpandedFootprint_covers_changes X C
    exact Or.inl (Or.inl ⟨c, hiso, hv⟩)
  · obtain ⟨C, hkeep, hIso⟩ :=
      interfaceExpandedFootprint_isolatedOutput_retainsChangedSpin X keep c hS
    refine ⟨C, hkeep, ?_⟩
    intro v hv
    apply interfaceExpandedFootprint_covers_changes X C
    exact Or.inl (Or.inr ⟨c, hIso, hv⟩)
  · by_cases hOutput : interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c
    · obtain ⟨C, hkeep, hIso⟩ :=
        interfaceExpandedFootprint_isolatedOutput_retainsChangedSpin X keep c hOutput
      refine ⟨C, hkeep, ?_⟩
      intro v hv
      apply interfaceExpandedFootprint_covers_changes X C
      exact Or.inl (Or.inr ⟨c, hIso, hv⟩)
    · have hraw : rebaseAxisDefectPatch
        (interfaceRetainedVerticalDefects X keep)
        (interfaceRetainedVerticalDefects_separated X keep)
        (interfaceRestrictedOutput X.lower X.verticalDefects keep) c ≠ φ.1 c := by
        exact hI
      by_cases hsupp : ∃ d ∈ interfaceRetainedVerticalDefects X keep,
          axisPlanePoint 2 c ∈ axisSupportLift 2 d.support
      · obtain ⟨d, hd, hc⟩ := hsupp
        rcases Finset.mem_filter.mp hd with ⟨hdorig, hselection⟩
        rcases hselection with ⟨_, hkeep⟩
        let d' : ↥X.verticalDefects := ⟨d, hdorig⟩
        have hkeep' : keep
            ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
              (Sum.inr d')) := by
          simpa [d'] using hkeep
        let C := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
          (Sum.inr d')
        have hkeepIso : (fun D => D = C)
            ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
              (Sum.inr d')) := rfl
        have hselected := interfaceComponents_restrictionRetainedData X keep d' hkeep'
        have hisolated := interfaceComponents_restrictionRetainedData X (fun D => D = C) d'
          hkeepIso
        have heq : interfaceRestrictedInterface X (fun D => D = C) c =
            interfaceRestrictedInterface X keep c :=
          (hisolated.1 c hc).trans (hselected.1 c hc).symm
        have hIso : interfaceRestrictedInterface X (fun D => D = C) c ≠ φ.1 c := by
          intro hφc
          apply hI
          exact heq.symm.trans hφc
        refine ⟨C, hkeep', ?_⟩
        intro v hv
        apply interfaceExpandedFootprint_covers_changes X C
        exact Or.inr ⟨c, hIso, hv⟩
      · have heq : rebaseAxisDefectPatch
          (interfaceRetainedVerticalDefects X keep)
          (interfaceRetainedVerticalDefects_separated X keep)
          (interfaceRestrictedOutput X.lower X.verticalDefects keep) c =
            interfaceRestrictedOutput X.lower X.verticalDefects keep c := by
          simp [rebaseAxisDefectPatch, hsupp]
        exact False.elim (hraw (heq.trans (Classical.not_not.mp hOutput)))

/-- A change in disagreement-bond status must change at least one endpoint spin. -/
private theorem interfaceChangedPlaquette_hasChangedEndpoint
    (σ reference : Cube → Bool) (b : Bond)
    (hchange : IsReferencePlaquette σ b ≠ IsReferencePlaquette reference b) :
    σ b.1 ≠ reference b.1 ∨
      σ (b.1 + TiltedIsing.unitVec b.2) ≠ reference (b.1 + TiltedIsing.unitVec b.2) := by
  by_cases h₀ : σ b.1 = reference b.1
  · by_cases h₁ : σ (b.1 + TiltedIsing.unitVec b.2) =
        reference (b.1 + TiltedIsing.unitVec b.2)
    · have heq : IsReferencePlaquette σ b = IsReferencePlaquette reference b := by
        simp [IsReferencePlaquette, h₀, h₁]
      exact False.elim (hchange heq)
    · exact Or.inr h₁
  · exact Or.inl h₀

private theorem interfaceExpandedFootprint_support_has_referenceFace
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    {v : HexVertex}
    (hv : v ∈ projectedFootprintTriangleSupport (interfaceExpandedFootprint X C)) :
    ∃ q ∈ interfaceExpandedFootprint X C, v ∈ projectedPlaquetteTriangles q.1 := by
  obtain ⟨q, hq, hv⟩ := hv
  refine ⟨q, hq, ?_⟩
  rcases hv with h | h
  · rw [h]
    simp [projectedPlaquetteTriangles]
  · rw [h]
    simp [projectedPlaquetteTriangles]

/-- The overlap graph of isolated expanded footprints on the physical quotient. Two distinct
base-history components are joined exactly when their quotient patterns `Q_C` overlap
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
def interfaceExpandedOverlapGraph
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    SimpleGraph ((interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) where
  Adj C D := C ≠ D ∧
    (interfaceExpandedFootprintProjected X C ∩ interfaceExpandedFootprintProjected X D).Nonempty
  symm := ⟨by
    intro C D h
    exact ⟨h.1.symm, by simpa [Set.inter_comm] using h.2⟩⟩
  loopless := ⟨fun C h => h.1 rfl⟩

/-- The union footprint of one connected component of the expanded-overlap graph. -/
def interfaceExpandedComponentUnion
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A : (interfaceExpandedOverlapGraph X).ConnectedComponent) :
    Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  ⋃ C ∈ A.supp, interfaceExpandedFootprintProjected X C

/-- The projected triangles of a cube are carried by one regrouped expanded footprint. -/
def interfaceExpandedGroupOwnsCube
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A : (interfaceExpandedOverlapGraph X).ConnectedComponent) (c : Cube) : Prop :=
  ∀ v ∈ cubeProjectionTriangles c,
    quotientHex (diagonalLattice n Θ₁ Θ₂) v ∈
      interfaceQuotientPatternTriangles (interfaceExpandedComponentUnion X A)

/-- A changed bond is assigned to an expanded group through one of its changed endpoint cubes.
When both endpoints change, the shared-face argument forces the same group. -/
def interfaceExpandedGroupOwnsChangedPlaquette
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (σ : Cube → Bool) (b : Bond)
    (A : (interfaceExpandedOverlapGraph X).ConnectedComponent) : Prop :=
  (σ b.1 ≠ φ.1 b.1 ∧ interfaceExpandedGroupOwnsCube X A b.1) ∨
    (σ (b.1 + TiltedIsing.unitVec b.2) ≠ φ.1 (b.1 + TiltedIsing.unitVec b.2) ∧
      interfaceExpandedGroupOwnsCube X A (b.1 + TiltedIsing.unitVec b.2))

/-- The overlap-component patterns cover exactly the union of the original expanded
footprints. This is the canonical regrouping by connected components of the overlap graph
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedComponentUnion_union
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    (⋃ A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
      interfaceExpandedComponentUnion X A) =
      ⋃ C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent,
        interfaceExpandedFootprintProjected X C := by
  ext q
  simp only [interfaceExpandedComponentUnion, Set.mem_iUnion, Set.mem_iUnion₂]
  constructor
  · rintro ⟨A, C, hC, hq⟩
    exact ⟨C, hq⟩
  · rintro ⟨C, hq⟩
    exact ⟨(interfaceExpandedOverlapGraph X).connectedComponentMk C, C,
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩

/-- Distinct regrouped expanded components have disjoint expanded footprints. If two unions
shared a face, their contributing base components would be adjacent in the overlap graph. -/
theorem interfaceExpandedComponentUnion_disjoint
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A B : (interfaceExpandedOverlapGraph X).ConnectedComponent) (hne : A ≠ B) :
    Disjoint (interfaceExpandedComponentUnion X A) (interfaceExpandedComponentUnion X B) := by
  apply Set.disjoint_left.mpr
  intro q hqA hqB
  obtain ⟨C, hCA, hqC⟩ := Set.mem_iUnion₂.mp hqA
  obtain ⟨D, hDB, hqD⟩ := Set.mem_iUnion₂.mp hqB
  have hCD : (interfaceExpandedOverlapGraph X).connectedComponentMk C =
      (interfaceExpandedOverlapGraph X).connectedComponentMk D := by
    by_cases heq : C = D
    · exact congrArg _ heq
    · apply SimpleGraph.ConnectedComponent.sound
      exact (show (interfaceExpandedOverlapGraph X).Adj C D from
        ⟨heq, q, ⟨hqC, hqD⟩⟩).reachable
  exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff A C).mp hCA).symm.trans
    (hCD.trans ((SimpleGraph.ConnectedComponent.mem_supp_iff B D).mp hDB)))

private theorem interfaceExpandedComponentUnion_subset_reference
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A : (interfaceExpandedOverlapGraph X).ConnectedComponent)
    {q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)}
    (hq : q ∈ interfaceExpandedComponentUnion X A) :
    q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
  obtain ⟨C, hC, hq⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨r, hr, rfl⟩ := hq
  exact ⟨r, interfaceExpandedFootprint_subset_reference X C hr, rfl⟩

/-- A lifted triangle of a base component's expanded footprint belongs to the triangle support
of its regrouped expanded component. -/
theorem interfaceExpandedComponentUnion_coversBaseTriangle
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A : (interfaceExpandedOverlapGraph X).ConnectedComponent)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (hC : C ∈ A.supp) {v : HexVertex}
    (hv : v ∈ projectedFootprintTriangleSupport (interfaceExpandedFootprint X C)) :
    quotientHex (diagonalLattice n Θ₁ Θ₂) v ∈
      interfaceQuotientPatternTriangles (interfaceExpandedComponentUnion X A) := by
  obtain ⟨q, hq, hvq⟩ := interfaceExpandedFootprint_support_has_referenceFace X C hv
  have hqA : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
      interfaceExpandedComponentUnion X A :=
    Set.mem_iUnion₂.mpr ⟨C, hC, ⟨q, hq, rfl⟩⟩
  apply (mem_interfaceQuotientPatternTriangles_iff
    (interfaceExpandedComponentUnion X A) (quotientHex (diagonalLattice n Θ₁ Θ₂) v)).2
  refine ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q, hqA, ?_⟩
  have hinc := quotientHex_mem_interfaceQuotientPlaquetteTriangles
    (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) q.1 v hvq
  simpa [quotientOrientedFace] using hinc

private theorem interfaceCubeProjectionTriangles_nonempty (c : Cube) :
    ∃ v : HexVertex, v ∈ cubeProjectionTriangles c := by
  let face : Fin 3 × Bool := (0, true)
  let b := cubeBoundaryBond c face
  let v := (plaquetteEdge b.1 b.2).1
  have hv : v ∈ projectedPlaquetteTriangles b := by
    simp [v, projectedPlaquetteTriangles]
  exact ⟨v, interfaceProjectedPlaquetteTriangles_subset_cubeProjectionTriangles c face hv⟩

/-- A cube's projected triangles cannot be carried by two distinct expanded components,
because any one of its triangle incidences has a unique reference face orbit. -/
theorem interfaceExpandedGroupOwnsCube_unique
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A B : (interfaceExpandedOverlapGraph X).ConnectedComponent) (c : Cube)
    (hA : interfaceExpandedGroupOwnsCube X A c)
    (hB : interfaceExpandedGroupOwnsCube X B c) : A = B := by
  obtain ⟨v, hv⟩ := interfaceCubeProjectionTriangles_nonempty c
  obtain ⟨q, hqA, hincA⟩ :=
    (mem_interfaceQuotientPatternTriangles_iff
      (interfaceExpandedComponentUnion X A)
      (quotientHex (diagonalLattice n Θ₁ Θ₂) v)).mp (hA v hv)
  obtain ⟨r, hrB, hincB⟩ :=
    (mem_interfaceQuotientPatternTriangles_iff
      (interfaceExpandedComponentUnion X B)
      (quotientHex (diagonalLattice n Θ₁ Θ₂) v)).mp (hB v hv)
  have hqref := interfaceExpandedComponentUnion_subset_reference X A hqA
  have hrref := interfaceExpandedComponentUnion_subset_reference X B hrB
  have hqr := referenceFaceOrbit_eq_of_incidence φ hφ q r hqref hrref
    (quotientHex (diagonalLattice n Θ₁ Θ₂) v) hincA hincB
  by_contra hne
  have hqB : q ∈ interfaceExpandedComponentUnion X B := by
    rw [hqr]
    exact hrB
  exact False.elim ((Set.disjoint_left.mp
    (interfaceExpandedComponentUnion_disjoint X A B hne)) hqA hqB)

/-- Every changed cube in a selected combination has a canonical expanded-overlap component
whose triangle support contains all of its projected triangles. -/
theorem interfacePerturbedExpandedFootprints_changedCubeHasExpandedOwner
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (c : Cube)
    (hchange :
      interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c ∨
      interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c ∨
      interfaceRestrictedInterface X keep c ≠ φ.1 c) :
    ∃ A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
      interfaceExpandedGroupOwnsCube X A c := by
  obtain ⟨C, hkeep, htri⟩ :=
    interfacePerturbedExpandedFootprints_combinationPreservesChangedCubes X keep c hchange
  let A := (interfaceExpandedOverlapGraph X).connectedComponentMk C
  have hCA : C ∈ A.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
  refine ⟨A, ?_⟩
  intro v hv
  exact interfaceExpandedComponentUnion_coversBaseTriangle X A C hCA (htri v hv)

/-- Face-adjacent changed cubes in one combined history have the same expanded owner. A common
projected triangle lies in both quotient triangle supports; reference-face incidence uniqueness
then contradicts disjointness if the two expanded components differ (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfacePerturbedExpandedFootprints_faceAdjacentChangesShareOwner
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (c d : Cube)
    (hc :
      interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c ∨
      interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c ∨
      interfaceRestrictedInterface X keep c ≠ φ.1 c)
    (hd :
      interfaceRestrictedIntermediate X.lower X.verticalDefects keep d ≠ φ.1 d ∨
      interfaceRestrictedOutput X.lower X.verticalDefects keep d ≠ φ.1 d ∨
      interfaceRestrictedInterface X keep d ≠ φ.1 d)
    (hcd : interfaceCubeFaceAdjacent c d) :
    ∃ A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
      interfaceExpandedGroupOwnsCube X A c ∧ interfaceExpandedGroupOwnsCube X A d := by
  obtain ⟨A, hA⟩ := interfacePerturbedExpandedFootprints_changedCubeHasExpandedOwner X keep c hc
  obtain ⟨B, hB⟩ := interfacePerturbedExpandedFootprints_changedCubeHasExpandedOwner X keep d hd
  have hAB : A = B := by
    by_contra hne
    obtain ⟨v, hvc, hvd⟩ := interfaceCubeFaceAdjacent_commonProjectedTriangle hcd
    obtain ⟨q, hqA, hincA⟩ :=
      (mem_interfaceQuotientPatternTriangles_iff
        (interfaceExpandedComponentUnion X A)
        (quotientHex (diagonalLattice n Θ₁ Θ₂) v)).mp (hA v hvc)
    obtain ⟨r, hrB, hincB⟩ :=
      (mem_interfaceQuotientPatternTriangles_iff
        (interfaceExpandedComponentUnion X B)
        (quotientHex (diagonalLattice n Θ₁ Θ₂) v)).mp (hB v hvd)
    have hqref := interfaceExpandedComponentUnion_subset_reference X A hqA
    have hrref := interfaceExpandedComponentUnion_subset_reference X B hrB
    have hqr := referenceFaceOrbit_eq_of_incidence φ hφ q r hqref hrref
      (quotientHex (diagonalLattice n Θ₁ Θ₂) v) hincA hincB
    have hrA : r ∈ interfaceExpandedComponentUnion X A := by
      rw [← hqr]
      exact hqA
    exact False.elim ((Set.disjoint_left.mp
      (interfaceExpandedComponentUnion_disjoint X A B hne)) hrA hrB)
  subst B
  exact ⟨A, hA, hB⟩

/-- Every plaquette whose disagreement status changes between one of the three stages and the
reference is assigned to exactly one expanded component. A changed endpoint supplies existence;
cube-owner uniqueness and the shared-face theorem give uniqueness (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfacePerturbedExpandedFootprints_changedPlaquetteHasUniqueOwner
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (σ : Cube → Bool)
    (hσ : σ = X.lower.intermediate ∨ σ = X.lower.finalSurface ∨ σ = X.interface)
    (b : Bond)
    (hchange : IsReferencePlaquette σ b ≠ IsReferencePlaquette φ.1 b) :
    ∃! A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
      interfaceExpandedGroupOwnsChangedPlaquette X σ b A := by
  have hfullChange (c : Cube) (hc : σ c ≠ φ.1 c) :
      X.lower.intermediate c ≠ φ.1 c ∨ X.lower.finalSurface c ≠ φ.1 c ∨
        X.interface c ≠ φ.1 c := by
    rcases hσ with hσ | hσ | hσ
    · subst σ
      exact Or.inl hc
    · subst σ
      exact Or.inr (Or.inl hc)
    · subst σ
      exact Or.inr (Or.inr hc)
  have hendpoints := interfaceChangedPlaquette_hasChangedEndpoint σ φ.1 b hchange
  have hex : ∃ A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
      interfaceExpandedGroupOwnsChangedPlaquette X σ b A := by
    rcases hendpoints with hleft | hright
    · have hrestricted :
          interfaceRestrictedIntermediate X.lower X.verticalDefects (fun _ => True) b.1 ≠ φ.1 b.1 ∨
          interfaceRestrictedOutput X.lower X.verticalDefects (fun _ => True) b.1 ≠ φ.1 b.1 ∨
          interfaceRestrictedInterface X (fun _ => True) b.1 ≠ φ.1 b.1 := by
        simpa using hfullChange b.1 hleft
      obtain ⟨A, hA⟩ := interfacePerturbedExpandedFootprints_changedCubeHasExpandedOwner
        X (fun _ => True) b.1 hrestricted
      exact ⟨A, Or.inl ⟨hleft, hA⟩⟩
    · let c := b.1 + TiltedIsing.unitVec b.2
      have hrestricted :
          interfaceRestrictedIntermediate X.lower X.verticalDefects (fun _ => True) c ≠ φ.1 c ∨
          interfaceRestrictedOutput X.lower X.verticalDefects (fun _ => True) c ≠ φ.1 c ∨
          interfaceRestrictedInterface X (fun _ => True) c ≠ φ.1 c := by
        simpa [c] using hfullChange c hright
      obtain ⟨A, hA⟩ := interfacePerturbedExpandedFootprints_changedCubeHasExpandedOwner
        X (fun _ => True) c hrestricted
      exact ⟨A, Or.inr ⟨hright, hA⟩⟩
  obtain ⟨A, hA⟩ := hex
  refine ⟨A, hA, ?_⟩
  intro B hB
  ·
    rcases hA with ⟨hAchange, hAowner⟩ | ⟨hAchange, hAowner⟩
    · rcases hB with ⟨hBchange, hBowner⟩ | ⟨hBchange, hBowner⟩
      · exact (interfaceExpandedGroupOwnsCube_unique X A B b.1 hAowner hBowner).symm
      · have hface : interfaceCubeFaceAdjacent b.1 (b.1 + TiltedIsing.unitVec b.2) :=
          ⟨b.2, Or.inl rfl⟩
        have hleft :
            interfaceRestrictedIntermediate X.lower X.verticalDefects (fun _ => True) b.1 ≠ φ.1 b.1 ∨
            interfaceRestrictedOutput X.lower X.verticalDefects (fun _ => True) b.1 ≠ φ.1 b.1 ∨
            interfaceRestrictedInterface X (fun _ => True) b.1 ≠ φ.1 b.1 := by
          simpa using hfullChange b.1 hAchange
        have hright :
            interfaceRestrictedIntermediate X.lower X.verticalDefects (fun _ => True)
              (b.1 + TiltedIsing.unitVec b.2) ≠ φ.1 (b.1 + TiltedIsing.unitVec b.2) ∨
            interfaceRestrictedOutput X.lower X.verticalDefects (fun _ => True)
              (b.1 + TiltedIsing.unitVec b.2) ≠ φ.1 (b.1 + TiltedIsing.unitVec b.2) ∨
            interfaceRestrictedInterface X (fun _ => True)
              (b.1 + TiltedIsing.unitVec b.2) ≠ φ.1 (b.1 + TiltedIsing.unitVec b.2) := by
          simpa using hfullChange (b.1 + TiltedIsing.unitVec b.2) hBchange
        obtain ⟨G, hGc, hGd⟩ :=
          interfacePerturbedExpandedFootprints_faceAdjacentChangesShareOwner
            X (fun _ => True) b.1 (b.1 + TiltedIsing.unitVec b.2) hleft hright hface
        have hAG := interfaceExpandedGroupOwnsCube_unique X A G b.1 hAowner hGc
        have hBG := interfaceExpandedGroupOwnsCube_unique X B G
          (b.1 + TiltedIsing.unitVec b.2) hBowner hGd
        exact (hAG.trans hBG.symm).symm
    · rcases hB with ⟨hBchange, hBowner⟩ | ⟨hBchange, hBowner⟩
      · have hface : interfaceCubeFaceAdjacent (b.1 + TiltedIsing.unitVec b.2) b.1 :=
          ⟨b.2, Or.inr rfl⟩
        have hleft :
            interfaceRestrictedIntermediate X.lower X.verticalDefects (fun _ => True)
              (b.1 + TiltedIsing.unitVec b.2) ≠ φ.1 (b.1 + TiltedIsing.unitVec b.2) ∨
            interfaceRestrictedOutput X.lower X.verticalDefects (fun _ => True)
              (b.1 + TiltedIsing.unitVec b.2) ≠ φ.1 (b.1 + TiltedIsing.unitVec b.2) ∨
            interfaceRestrictedInterface X (fun _ => True)
              (b.1 + TiltedIsing.unitVec b.2) ≠ φ.1 (b.1 + TiltedIsing.unitVec b.2) := by
          simpa using hfullChange (b.1 + TiltedIsing.unitVec b.2) hAchange
        have hright :
            interfaceRestrictedIntermediate X.lower X.verticalDefects (fun _ => True) b.1 ≠ φ.1 b.1 ∨
            interfaceRestrictedOutput X.lower X.verticalDefects (fun _ => True) b.1 ≠ φ.1 b.1 ∨
            interfaceRestrictedInterface X (fun _ => True) b.1 ≠ φ.1 b.1 := by
          simpa using hfullChange b.1 hBchange
        obtain ⟨G, hGc, hGd⟩ :=
          interfacePerturbedExpandedFootprints_faceAdjacentChangesShareOwner
            X (fun _ => True) (b.1 + TiltedIsing.unitVec b.2) b.1 hleft hright hface
        have hAG := interfaceExpandedGroupOwnsCube_unique X A G
          (b.1 + TiltedIsing.unitVec b.2) hAowner hGc
        have hBG := interfaceExpandedGroupOwnsCube_unique X B G b.1 hBowner hGd
        exact (hAG.trans hBG.symm).symm
      · exact interfaceExpandedGroupOwnsCube_unique X A B
          (b.1 + TiltedIsing.unitVec b.2) hAowner hBowner |>.symm

/-- Every old base-component footprint remains inside its regrouped expanded footprint. -/
theorem interfaceExpandedComponentUnion_contains_base
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A : (interfaceExpandedOverlapGraph X).ConnectedComponent)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (hC : C ∈ A.supp) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 ⊆
      interfaceExpandedComponentUnion X A := by
  intro q hq
  obtain ⟨q, hq, rfl⟩ := hq
  exact Set.mem_iUnion₂.mpr ⟨C, hC, ⟨q, interfaceExpandedFootprint_old_subset X C hq, rfl⟩⟩

/-- A retained third-stage defect carries the same interface state in its isolated base group as
in any selected combination that retains that group. Consequently, every changed cube of the
combined interface that lies in this defect's support is also changed in the isolated history
used to define its expanded footprint (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedFootprint_isolatedInterface_retainsVerticalChange
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥X.verticalDefects)
    (hkeep : keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr d)))
    (c : Cube) (hc : axisPlanePoint 2 c ∈ axisSupportLift 2 d.val.support)
    (hchange : interfaceRestrictedInterface X keep c ≠ φ.1 c) :
    interfaceRestrictedInterface X
      (fun C => C = (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
        (Sum.inr d)) c ≠ φ.1 c := by
  let C := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
    (Sum.inr d)
  have hkeepIso : (fun D => D = C)
      ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
        (Sum.inr d)) := rfl
  have hselected := interfaceComponents_restrictionRetainedData X keep d hkeep
  have hisolated := interfaceComponents_restrictionRetainedData X (fun D => D = C) d hkeepIso
  have heq : interfaceRestrictedInterface X (fun D => D = C) c =
      interfaceRestrictedInterface X keep c :=
    (hisolated.1 c hc).trans (hselected.1 c hc).symm
  intro hφc
  apply hchange
  exact heq.symm.trans hφc

/-- Every elementary triangle projected from a selected third-stage changed cube is in the
expanded footprint of the base group containing its retained vertical defect. This combines the
local state preservation above with the coverage part of the definition of `Q_C`
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedFootprint_covers_retainedVerticalChange
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop)
    (d : ↥X.verticalDefects)
    (hkeep : keep ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr d)))
    (c : Cube) (hc : axisPlanePoint 2 c ∈ axisSupportLift 2 d.val.support)
    (hchange : interfaceRestrictedInterface X keep c ≠ φ.1 c) :
    ∀ v ∈ cubeProjectionTriangles c,
      v ∈ projectedFootprintTriangleSupport
        (interfaceExpandedFootprint X
          ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
            (Sum.inr d))) := by
  let C := (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
    (Sum.inr d)
  have hisolated := interfaceExpandedFootprint_isolatedInterface_retainsVerticalChange
    X keep d hkeep c hc hchange
  have hcoverage := interfaceExpandedFootprint_covers_changes X C
  intro v hv
  apply hcoverage
  exact Or.inr ⟨c, hisolated, hv⟩

/-- Deleting one regrouped expanded component is deletion of the union of its whole base groups.
The independent-deletion theorem supplies the admissible reconstructed history and exact energy
identity (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedGroup_independentDeletion
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A : (interfaceExpandedOverlapGraph X).ConnectedComponent) :
    InterfaceComponentsDeletionStatement X (fun C => C ∈ A.supp) := by
  exact interfaceComponents_independentDeletion X (fun C => C ∈ A.supp)

/-- The base groups selected by one component of the expanded-overlap graph, represented by the
canonical isolated proposed groups from the exact positive-budget history equivalence. -/
noncomputable def interfaceExpandedGroupBaseFinset
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A : (interfaceExpandedOverlapGraph X).ConnectedComponent) :
    Finset (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent := by
  classical
  exact (interfaceBudgetBaseComponents X).filter fun C => C ∈ A.supp

/-- Flatten a finite family of expanded-overlap components back to its selected base components.
Distinct expanded graph components have disjoint supports, so this is an ordinary finite union. -/
noncomputable def interfaceExpandedGroupsBaseFinset
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (J : Finset (interfaceExpandedOverlapGraph X).ConnectedComponent) :
    Finset (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent := by
  classical
  exact J.biUnion (interfaceExpandedGroupBaseFinset X)

/-- The quotient footprint of the expanded pattern of one proposed base component. -/
def interfaceProposedGroupExpandedProjectedFootprint
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  interfaceExpandedFootprintProjected G.history G.component

/-- Flattened carrier for a compatible family of expanded components in `W`. Each such family is
represented by its constituent complete base groups after the unique overlap regrouping. -/
abbrev InterfaceExpandedCompatibleComponentCollection
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :=
  {S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W //
    ∀ G ∈ S.1.1,
      interfaceProposedGroupExpandedProjectedFootprint G ⊆ (W : Set _)}

/-- The restricted positive sum over compatible expanded-component families is bounded by the
ordinary interface component sum, since flattening an expanded family forgets only the extra
`Q_C ⊆ W` restriction (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedComponentCollection_sum_le_baseCoefficient
    (t : ℝ) (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))):
    (∑' S : {S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W //
      ∀ G ∈ S.1.1,
        interfaceProposedGroupExpandedProjectedFootprint G ⊆ (W : Set _)},
      interfaceCompatibleComponentCollectionWeight t S.1.1) ≤
      (interfacePositiveBudgetComponentCoefficients (φ := φ) (hφ := hφ) t).1 W := by
  unfold interfacePositiveBudgetComponentCoefficients
  change (∑' S : {S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W //
      ∀ G ∈ S.1.1,
        interfaceProposedGroupExpandedProjectedFootprint G ⊆ (W : Set _)},
      interfaceCompatibleComponentCollectionWeight t S.1.1) ≤
    ∑' S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W,
      interfaceCompatibleComponentCollectionWeight t S.1
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (show Function.Injective (Subtype.val :
      {S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W //
        ∀ G ∈ S.1.1,
          interfaceProposedGroupExpandedProjectedFootprint G ⊆ (W : Set _)} →
        @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) from Subtype.val_injective)
    (fun S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W =>
      interfaceCompatibleComponentCollectionWeight t S.1)

 /-- Statement of the expanded-family positive sum bound, with shared constants across all
periods and reference surfaces (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
def InterfacePerturbedExpandedFootprintBudgetStatement : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
    ∀ (n' Θ₁' Θ₂' : ℕ+) (φ' : PeriodicTorusSurface n' Θ₁' Θ₂')
      (hφ' : IsMonotoneSurface φ'.1)
      (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n' Θ₁' Θ₂'))),
      (W : Set _) ⊆ interfaceQuotientFaces n' Θ₁' Θ₂' φ'.1 →
      (∑' S : {S : @InterfaceCompatibleComponentCollection n' Θ₁' Θ₂' φ' hφ' W //
        ∀ G ∈ S.1.1,
          interfaceProposedGroupExpandedProjectedFootprint G ⊆ (W : Set _)},
        interfaceCompatibleComponentCollectionWeight t S.1.1) ≤
        ENNReal.ofReal (Real.exp (interfacePositiveBudgetRate C t * W.card))

/-- The expanded-family positive sum has the source exponential bound. Its carrier is flattened
to compatible base groups; the `Q ⊆ W` restriction implies the old-footprint restriction, and
forgetting it only enlarges the sum to `Fᶦ_t(W)` (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfacePerturbedExpandedFootprint_regroupedBudget :
    InterfacePerturbedExpandedFootprintBudgetStatement := by
  obtain ⟨C, t₀, hC, hbudget⟩ := interfacePositiveBudget_prop
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ W hW
  have hcoeff := (hbudget t ht n Θ₁ Θ₂ φ hφ).1 W hW
  exact (interfaceExpandedComponentCollection_sum_le_baseCoefficient t W).trans
    hcoeff

/-- Any finite selection of regrouped expanded components can be deleted simultaneously by
retaining exactly their constituent base components (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedGroups_independentDeletion
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (J : Finset (interfaceExpandedOverlapGraph X).ConnectedComponent) :
    InterfaceComponentsDeletionStatement X
      (fun C => C ∈ interfaceExpandedGroupsBaseFinset X J) := by
  exact interfaceComponents_independentDeletion X
    (fun C => C ∈ interfaceExpandedGroupsBaseFinset X J)

/-- Any finite selection of regrouped expanded components can be inserted simultaneously, with
the exact sum of the allocated base-component excesses (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedGroups_independentInsertion
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (J : Finset (interfaceExpandedOverlapGraph X).ConnectedComponent) :
    ∃ H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      H.excess = ∑ C ∈ interfaceExpandedGroupsBaseFinset X J,
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2 := by
  classical
  let I := interfaceExpandedGroupsBaseFinset X J
  let G := interfaceBudgetIsolatedGroup X
  have hgroups : ∀ C ∈ I, ∀ D ∈ I, C ≠ D →
      Disjoint (interfaceProposedGroupFootprint (G C))
        (interfaceProposedGroupFootprint (G D)) := by
    intro C hC D hD hne
    rw [interfaceBudgetIsolatedGroup_footprint_eq_component]
    rw [interfaceBudgetIsolatedGroup_footprint_eq_component]
    exact interfaceBaseFootprintComponents_disjoint X.lower X.verticalDefects C D hne
  obtain ⟨H, -, -, -, -, -, -, -, henergy⟩ :=
    interfaceProposedGroups_independentInsertion I G hgroups
  refine ⟨H, ?_⟩
  rw [henergy]
  apply Finset.sum_congr rfl
  intro C hC
  simpa [G, interfaceBudgetIsolatedGroup] using interfaceBudgetIsolatedHistory_energy X C

/-- Insert the base components in one expanded-overlap group simultaneously. Their old assigned
footprints are pairwise disjoint, so the interface insertion theorem applies even though their
expanded footprints overlap. The resulting excess is the sum of their allocated excesses
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedGroup_independentInsertion
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A : (interfaceExpandedOverlapGraph X).ConnectedComponent) :
    ∃ H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      H.excess = ∑ C ∈ interfaceExpandedGroupBaseFinset X A,
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2 := by
  classical
  let I := interfaceExpandedGroupBaseFinset X A
  let G := interfaceBudgetIsolatedGroup X
  have hgroups : ∀ C ∈ A.supp, ∀ D ∈ A.supp, C ≠ D →
      Disjoint (interfaceProposedGroupFootprint (G C))
        (interfaceProposedGroupFootprint (G D)) := by
    intro C hC D hD hne
    rw [interfaceBudgetIsolatedGroup_footprint_eq_component]
    rw [interfaceBudgetIsolatedGroup_footprint_eq_component]
    exact interfaceBaseFootprintComponents_disjoint X.lower X.verticalDefects C D hne
  have hgroupsI : ∀ C ∈ I, ∀ D ∈ I, C ≠ D →
      Disjoint (interfaceProposedGroupFootprint (G C))
        (interfaceProposedGroupFootprint (G D)) := by
    intro C hC D hD hne
    exact hgroups C (Finset.mem_filter.mp hC).2 D (Finset.mem_filter.mp hD).2 hne
  obtain ⟨H, -, -, -, -, -, -, -, henergy⟩ :=
    interfaceProposedGroups_independentInsertion I G hgroupsI
  refine ⟨H, ?_⟩
  rw [henergy]
  apply Finset.sum_congr rfl
  intro C hC
  simpa [G, interfaceBudgetIsolatedGroup] using interfaceBudgetIsolatedHistory_energy X C

/-- Regrouping by quotient overlap gives canonical expanded components with pairwise disjoint
patterns, independent deletion and insertion, additive excess, and the restricted positive
budget (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). The compatible-family sum is flattened to its unique collection of
base components; connected components of the induced overlap graph recover the regrouped
family. -/
theorem interfacePerturbedExpandedFootprints_regroupIndependenceAndBudget :
    (∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1)
      (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ),
      (∀ A B : (interfaceExpandedOverlapGraph X).ConnectedComponent, A ≠ B →
        Disjoint (interfaceExpandedComponentUnion X A)
          (interfaceExpandedComponentUnion X B)) ∧
      (∀ A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
        InterfaceComponentsDeletionStatement X (fun C => C ∈ A.supp)) ∧
      (∀ A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
        ∃ H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          H.excess = ∑ C ∈ interfaceExpandedGroupBaseFinset X A,
            (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2)) ∧
      InterfacePerturbedExpandedFootprintBudgetStatement := by
  refine ⟨?_, ?_⟩
  · intro n Θ₁ Θ₂ φ hφ X
    refine ⟨?_, ?_, ?_⟩
    · intro A B hne
      exact interfaceExpandedComponentUnion_disjoint X A B hne
    · intro A
      exact interfaceExpandedGroup_independentDeletion X A
    · intro A
      exact interfaceExpandedGroup_independentInsertion X A
  · exact interfacePerturbedExpandedFootprint_regroupedBudget

/-- The quotient projection of the expanded footprint adds at most three times the allocated
component excess to the old footprint (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). This is the exact size clause in the
source proposition; the proof applies the three-stage projected-excess estimate. -/
theorem interfacePerturbedExpandedFootprint_projection_size_bound
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    (((quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        interfaceExpandedFootprint X C) \
      (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1)).ncard : ℝ) ≤
      3 * (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2 := by
  exact (interfaceExpandedFootprint_projectionSizeBound X C).2

end TiltedIsing.Impl.Interface
end

/-!
## Available geometric clauses

```lean
theorem interfacePerturbedExpandedFootprint_availableGeometricSteps
 (X: CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
 (C: (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent):
 let P := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1
 let E := (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2
 let W := quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' P
 (((quotientHex (diagonalLattice n Θ₁ Θ₂) ''
 interfaceIsolatedChangedTriangles X C) \ interfaceQuotientPatternTriangles W).ncard: ℝ) ≤
 3 * E ∧
 (((quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 interfaceExpandedFootprint X C) \ W).ncard: ℝ) ≤ 3 * E ∧
 (let keep := fun D => D = C
 projectCubeSet
 {c | interfaceRestrictedIntermediate X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
 projectCubeSet
 {c | interfaceRestrictedOutput X.lower X.verticalDefects keep c ≠ φ.1 c} ∪
 projectCubeSet {c | interfaceRestrictedInterface X keep c ≠ φ.1 c} ⊆
 projectedFootprintTriangleSupport (interfaceExpandedFootprint X C)) ∧
 ((quotientPhysicalFaceGraph (tiltedTorusQuotientCarrier n Θ₁ Θ₂)).induce W).Connected ∧
 W ⊆ quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 interfaceExpandedFootprint X C
```

- The first two conjuncts are exactly `interfaceExpandedFootprint_projectionSizeBound` and
 use the isolated excess identity plus the projection-excess inequality.
- The third conjunct says the three isolated changed-cube projections are covered by the expanded
 triangle support, from `interfaceExpandedFootprint_covers_changes`.
- The final conjunct gives only connectedness of the old footprint and its inclusion in the
 expanded physical-face image, from `interfaceExpandedFootprint_connectedCore`.
- This helper does not prove the source's full added-projection attachment, determination,
 combination, regrouping, additive excess, or positive-sum clauses. In particular, the old-core
 connectedness is not the full `#connectedness` child in the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`].

## `prop:interface-perturbed-expanded-footprints#projection-size-bound`

```lean
theorem interfacePerturbedExpandedFootprint_projection_size_bound
 (X: CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
 (C: (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent):
 (((quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 interfaceExpandedFootprint X C) \
 (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
 (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1)).ncard: ℝ) ≤
 3 * (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2
```

* Actual complete interface history: `X`; its periods, reference and monotonicity are implicit.
* Base component: `C` in the connected-component carrier of the actual interface overlap graph.
* Expanded and old footprints: respectively `interfaceExpandedFootprint X C` and the first
 coordinate of `interfaceBaseFootprintComponents ... C`.
* Quotient projection and size: the conclusion counts the quotient faces in the expanded image
 but outside the old image, and bounds that cardinality by `3 E_C`.
-/

/-!
## `prop:interface-perturbed-expanded-footprints#regroup-independence-and-budget`

```lean
theorem interfacePerturbedExpandedFootprints_regroupIndependenceAndBudget :
    (∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
      (hφ : IsMonotoneSurface φ.1)
      (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ),
      (∀ A B : (interfaceExpandedOverlapGraph X).ConnectedComponent, A ≠ B →
        Disjoint (interfaceExpandedComponentUnion X A)
          (interfaceExpandedComponentUnion X B)) ∧
      (∀ A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
        InterfaceComponentsDeletionStatement X (fun C => C ∈ A.supp)) ∧
      (∀ A : (interfaceExpandedOverlapGraph X).ConnectedComponent,
        ∃ H : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          H.excess = ∑ C ∈ interfaceExpandedGroupBaseFinset X A,
            (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2)) ∧
      InterfacePerturbedExpandedFootprintBudgetStatement
```

* Periods, reference and monotonicity: the first binders `n Θ₁ Θ₂ φ hφ`; no additional geometric
  hypothesis is imposed.
* Actual complete history: `X` is quantified in the source order.
* Regrouped expanded components: the `ConnectedComponent` carrier of the quotient overlap graph.
* Disjoint expanded patterns: the first component clause gives pairwise disjoint quotient unions.
* Independent deletion: the second component clause uses the source deletion statement for the
  constituent base components of one expanded component.
* Independent insertion and additive excess: the third component clause constructs an actual
  complete history with the sum of its allocated base-component excesses.
* Positive family budget: `InterfacePerturbedExpandedFootprintBudgetStatement` states the
  restricted compatible-family sum bound with one `C,t₀` shared over all periods and references.
  Its flattened carrier has a unique regrouping into connected components of the quotient
  overlap graph.
* The statement is the `#regroup-independence-and-budget` child in the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]. Its connected
  overlap graph itself makes the regrouping canonical; the exact-cover identity is
  `interfaceExpandedComponentUnion_union`.
-/
