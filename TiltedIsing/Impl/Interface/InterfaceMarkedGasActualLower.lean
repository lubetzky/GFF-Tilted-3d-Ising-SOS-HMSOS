-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasActualSlices

/-! # Actual lower column transport under a reference change -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- On each column of an actual lower-component footprint, the transported
isolated intermediate agrees with the original isolated intermediate. -/
theorem interfaceMarkedGas_actualLower_intermediate_column
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (z : Square) (hq : columnReferenceFace (interfaceReferenceSurface M).1 z ∈
      historyFootprint a.history.lower C) (k : ℤ) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    sosPositiveLocality_outerIntermediate (hψ := sosPhysicalImageReference_monotone N)
      X (historyFootprint a.history.lower C) (sosEnlargedIsolatedComponent_footprint a.history.lower C)
      (interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch)
      (z.1, z.2, k) = X.history.intermediate (z.1, z.2, k) := by
  exact interfaceComponentsLowerTransport_intermediate_column _ _ _ _ _ z hq k

/-- On each column of an actual lower-component footprint, the transported
isolated final surface agrees with the original isolated final surface. -/
theorem interfaceMarkedGas_actualLower_final_column
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (z : Square) (hq : columnReferenceFace (interfaceReferenceSurface M).1 z ∈
      historyFootprint a.history.lower C) (k : ℤ) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    sosPositiveLocality_finalSurface (hψ := sosPhysicalImageReference_monotone N)
      X (historyFootprint a.history.lower C) (sosEnlargedIsolatedComponent_footprint a.history.lower C)
      (interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch)
      (z.1, z.2, k) = X.history.finalSurface (z.1, z.2, k) := by
  exact interfaceComponentsLowerTransport_final_column _ _ _ _ _ z hq k

/-- The actual lower component has the same intermediate and final
disagreements with its reference on every column of its footprint. -/
theorem interfaceMarkedGas_actualLower_disagreements_column
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (z : Square) (hq : columnReferenceFace (interfaceReferenceSurface M).1 z ∈
      historyFootprint a.history.lower C) (k : ℤ) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    (sosPositiveLocality_outerIntermediate (hψ := sosPhysicalImageReference_monotone N)
      X (historyFootprint a.history.lower C) (sosEnlargedIsolatedComponent_footprint a.history.lower C)
      (interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch)
      (z.1, z.2, k) ≠ (interfaceReferenceSurface N).1 (z.1, z.2, k) ↔
        X.history.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k)) ∧
    (sosPositiveLocality_finalSurface (hψ := sosPhysicalImageReference_monotone N)
      X (historyFootprint a.history.lower C) (sosEnlargedIsolatedComponent_footprint a.history.lower C)
      (interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch)
      (z.1, z.2, k) ≠ (interfaceReferenceSurface N).1 (z.1, z.2, k) ↔
        X.history.finalSurface (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k)) := by
  have href := interfaceComponents_referenceColumn_eq (sosPhysicalImageReference_monotone M)
    (sosPhysicalImageReference_monotone N) (historyFootprint a.history.lower C)
    (interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch)
    z hq k
  dsimp only
  rw [interfaceMarkedGas_actualLower_intermediate_column U hn M N β t g B hB a ha C hpatch z hq k,
    interfaceMarkedGas_actualLower_final_column U hn M N β t g B hB a ha C hpatch z hq k, ← href]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The assembled transported lower history retains the final surface on
every column carried by an actual lower component. -/
theorem interfaceMarkedGas_actualLower_assembled_final_column
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (z : Square) (hq : columnReferenceFace (interfaceReferenceSurface M).1 z ∈
      historyFootprint a.history.lower C) (k : ℤ) :
    (interfaceComponentsLowerHistoryTransport (hψ := sosPhysicalImageReference_monotone N)
      a (interfaceProposedGroupFootprint a)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a ha hpatch)).finalSurface (z.1, z.2, k) =
      a.history.lower.finalSurface (z.1, z.2, k) := by
  have hC : C ∈ interfaceProposedLowerComponentFinset a := by
    obtain ⟨e, heC, _⟩ := Set.mem_iUnion₂.mp hq
    letI : Fintype (HistoryDefect a.history.lower) := Fintype.ofFinite _
    unfold interfaceProposedLowerComponentFinset
    apply Finset.mem_image.mpr
    exact ⟨e, Finset.mem_univ _, (SimpleGraph.ConnectedComponent.mem_supp_iff C e).mp heC⟩
  exact interfaceComponentsLowerHistoryTransport_final_column a
    (sosPhysicalImageReference_monotone N) _ _ _ C hC z hq k

/-- The assembled final surface has the same disagreement with its new reference
as the original final surface on every actual lower-component column. -/
theorem interfaceMarkedGas_actualLower_assembled_final_disagreement
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (z : Square) (hq : columnReferenceFace (interfaceReferenceSurface M).1 z ∈
      historyFootprint a.history.lower C) (k : ℤ) :
    ((interfaceComponentsLowerHistoryTransport (hψ := sosPhysicalImageReference_monotone N)
      a (interfaceProposedGroupFootprint a)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a ha hpatch)).finalSurface (z.1, z.2, k) ≠
      (interfaceReferenceSurface N).1 (z.1, z.2, k)) ↔
      a.history.lower.finalSurface (z.1, z.2, k) ≠
        (interfaceReferenceSurface M).1 (z.1, z.2, k) := by
  have href := interfaceComponents_referenceColumn_eq (sosPhysicalImageReference_monotone M)
    (sosPhysicalImageReference_monotone N) (historyFootprint a.history.lower C)
    (interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch)
    z hq k
  rw [interfaceMarkedGas_actualLower_assembled_final_column U hn M N β t g B hB a ha C hpatch z hq k,
    ← href]

/-- Actual lower-component incidence slices admit a bijection preserving each
projected slice when the gas pattern lies in the comparison reference patch. -/
theorem interfaceMarkedGas_actualLower_sliceEquiv
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M) :=
      ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
        sosEnlargedIsolatedComponent a.history.lower C,
        sosEnlargedIsolatedComponent_mem a.history.lower C⟩
    let P := historyFootprint a.history.lower C
    let hfoot := sosEnlargedIsolatedComponent_footprint a.history.lower C
    let hN := interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch
    let Y := sosPositiveLocality_componentHistoryTransport (hψ := sosPhysicalImageReference_monotone N)
      X P hfoot hN
    ∃ e : SosStackCoverActualPieceIndex X.history X.component ≃
        SosStackCoverActualPieceIndex Y.history Y.component,
      ∀ i, projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces X.history X.component i) =
        projectedPieceTiles n Θ₁ Θ₂ (sosStackCoverComponentPeriodicPieces Y.history Y.component (e i)) := by
  dsimp only
  let X : SosSingleComponentHistory n Θ₁ Θ₂ (interfaceReferenceSurface M)
      (sosPhysicalImageReference_monotone M) :=
    ⟨sosSelectedTwoStepHistory a.history.lower (fun D => D = C),
      sosEnlargedIsolatedComponent a.history.lower C,
      sosEnlargedIsolatedComponent_mem a.history.lower C⟩
  let P := historyFootprint a.history.lower C
  have hfoot : sosSingleComponentFootprint X = P := sosEnlargedIsolatedComponent_footprint a.history.lower C
  have hN : P ⊆ orientedReferenceFaces (interfaceReferenceSurface N).1 :=
    interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch
  refine ⟨sosSmallLocality_actualPieceEquiv (hψ := sosPhysicalImageReference_monotone N) X P hfoot hN, ?_⟩
  intro i
  exact sosSmallLocality_actualPieceEquiv_image (hψ := sosPhysicalImageReference_monotone N) X P hfoot hN i

/-- The two actual references agree on every column whose source reference
face lies in an actual atom's expanded footprint. -/
theorem interfaceMarkedGas_actualExpanded_referenceColumn_eq
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (z : Square) (hq : columnReferenceFace (interfaceReferenceSurface M).1 z ∈
      interfaceExpandedFootprint a.history a.component) (k : ℤ) :
    (interfaceReferenceSurface M).1 (z.1, z.2, k) =
      (interfaceReferenceSurface N).1 (z.1, z.2, k) := by
  exact interfaceComponents_referenceColumn_eq (sosPhysicalImageReference_monotone M)
    (sosPhysicalImageReference_monotone N) (interfaceExpandedFootprint a.history a.component)
    (interfaceMarkedGas_actualExpandedFootprint_subset_reference U hn M N β t g B hB a ha hpatch)
    z hq k

/-- Deleting components that do not change a column preserves its intermediate state. -/
theorem interfaceMarkedGas_selectedIntermediate_column
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (keep : (historyOverlapGraph h).ConnectedComponent → Prop) (z : Square)
    (hkeep : ∀ d : HistoryDefect h, historyDefectChangesColumn h z d →
      keep ((historyOverlapGraph h).connectedComponentMk d)) (k : ℤ) :
    h.intermediate (z.1, z.2, k) =
      (sosSelectedTwoStepHistory h keep).intermediate (z.1, z.2, k) := by
  let c : Cube := (z.1, z.2, k)
  have hretain : ∀ d ∈ h.outerDefects,
      d.configuration c ≠ φ.1 c → d ∈ sosSelectedOuterSubfamily h keep := by
    intro d hd hchange
    let a : HistoryOuterDefect h := ⟨d, hd⟩
    have hk := hkeep (Sum.inl a) (by
      simp [historyDefectChangesColumn, a]
      exact ⟨k, hchange⟩)
    exact Finset.mem_filter.mpr ⟨hd, ⟨hd, hk⟩⟩
  change h.intermediate c = sosSelectedIntermediate h keep c
  rw [h.intermediateIsPatch]
  exact (combineAxisDefectSubfamily_eq_of_changesRetained h.outerDefects
    (sosSelectedOuterSubfamily h keep) h.outerSeparated
    (sosSelectedOuterSubfamily_separated h keep) (Finset.filter_subset _ _) c hretain).symm

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Inserting transported lower components preserves the intermediate column. -/
theorem interfaceMarkedGas_lowerHistoryTransport_intermediate_column
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    {ψ : PeriodicTorusSurface n Θ₁ Θ₂} (hψ : IsMonotoneSurface ψ.1)
    (P : Set OrientedReferenceFace)
    (hGP : interfaceProposedGroupFootprint G ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (C : (historyOverlapGraph G.history.lower).ConnectedComponent)
    (hC : C ∈ interfaceProposedLowerComponentFinset G)
    (z : Square) (hq : columnReferenceFace φ.1 z ∈ historyFootprint G.history.lower C)
    (k : ℤ) :
    (interfaceComponentsLowerHistoryTransport (ψ := ψ) (hψ := hψ)
      G P hGP hψP).intermediate
        (z.1, z.2, k) = G.history.lower.intermediate (z.1, z.2, k) := by
  classical
  let PC := historyFootprint G.history.lower C
  let Y := interfaceLocalityLowerSOSCarrier G C
  have hPC : PC ⊆ P :=
    interfaceProposedGroup_lowerFootprint_subset G C |>.trans hGP
  have hψPC : PC ⊆ orientedReferenceFaces ψ.1 := fun q hq => hψP (hPC hq)
  let q := columnReferenceFace φ.1 z
  have hqP : q ∈ P := hGP (interfaceProposedGroup_lowerFootprint_subset G C hq)
  obtain ⟨Mψ, hMψ⟩ := ψ.property
  have hψgraph := graphConfiguration_of_verticalAntitone ψ.1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ Mψ ψ.1 hMψ 2) hψ.2.2
  have hcolumnFace : columnReferenceFace ψ.1 z = q := by
    have hheight := (columnReferenceFace_mem_iff φ.1 ψ.1 hψgraph z).mp (hψP hqP)
    simp [q, columnReferenceFace, hheight]
  let I := interfaceProposedLowerComponentFinset G
  let YT := interfaceComponentsLowerComponentTransport
    (ψ := ψ) (hψ := hψ) G P hGP hψP C
  let X : (historyOverlapGraph G.history.lower).ConnectedComponent →
      SosIndependentHistoryComponent n Θ₁ Θ₂ ψ hψ :=
    interfaceComponentsLowerComponentTransport G P hGP hψP
  let hd := interfaceComponentsLowerComponentTransport_pairwiseDisjoint
    (ψ := ψ) (hψ := hψ) G P hGP hψP
  let H := sosIndependentInsertedHistory I X hd
  let i : {D // D ∈ I} := ⟨C, hC⟩
  let Cnew := sosGrouping_insertedComponent I X hd i
  let keepNew := fun D => D = Cnew
  have hqNew : q ∈ historyFootprint H Cnew := by
    rw [sosGrouping_insertedComponent_rawFootprint I X hd i,
      interfaceComponentsLowerComponentTransport_footprint G P hGP hψP C]
    simpa [q] using hq
  have hkeepNew : ∀ d : HistoryDefect H,
      historyDefectChangesColumn H z d →
        keepNew ((historyOverlapGraph H).connectedComponentMk d) := by
    intro d hchange
    change (historyOverlapGraph H).connectedComponentMk d = Cnew
    by_contra hne
    have hface := historyDefectChangesColumn_face_mem H z d hchange
    have hfaceD := historyAssignedFootprint_subset_component H d hface
    exact (Set.disjoint_left.mp (historyFootprint_disjoint H Cnew
      ((historyOverlapGraph H).connectedComponentMk d) (fun heq => hne heq.symm))
      hqNew (hcolumnFace ▸ hfaceD))
  have hglobal := interfaceMarkedGas_selectedIntermediate_column H keepNew z hkeepNew k
  have hrestriction := sosGrouping_insertedRestriction_eq I X hd i
  have hglobalComponent :
      (sosSelectedTwoStepHistory H keepNew).intermediate (z.1, z.2, k) =
        (sosIndependentHistoryComponentHistory (X C)).intermediate (z.1, z.2, k) := by
    exact congrArg (fun h : twoStepHistory n Θ₁ Θ₂ ψ hψ =>
      h.intermediate (z.1, z.2, k)) hrestriction
  have htransport := interfaceComponentsLowerTransport_intermediate_column
    Y hψ PC (interfaceLocalityLowerSOSCarrier_footprint G C) hψPC z hq k
  have hsourceSelected :
      (interfaceLocalityLowerSOSCarrier G C).history.intermediate
          (z.1, z.2, k) = G.history.lower.intermediate (z.1, z.2, k) := by
    let keepOld : (historyOverlapGraph G.history.lower).ConnectedComponent → Prop :=
      fun D => D = C
    have hkeepOld : ∀ d : HistoryDefect G.history.lower,
        historyDefectChangesColumn G.history.lower z d →
          keepOld ((historyOverlapGraph G.history.lower).connectedComponentMk d) := by
      intro d hchange
      change (historyOverlapGraph G.history.lower).connectedComponentMk d = C
      by_contra hne
      have hface := historyDefectChangesColumn_face_mem G.history.lower z d hchange
      have hfaceD := historyAssignedFootprint_subset_component G.history.lower d hface
      exact (Set.disjoint_left.mp (historyFootprint_disjoint G.history.lower C
        ((historyOverlapGraph G.history.lower).connectedComponentMk d)
        (fun heq => hne heq.symm))
        hq hfaceD)
    have hselected := interfaceMarkedGas_selectedIntermediate_column
      G.history.lower keepOld z hkeepOld k
    exact hselected.symm
  have htransport' :
      (sosIndependentHistoryComponentHistory (X C)).intermediate
          (z.1, z.2, k) =
        (interfaceLocalityLowerSOSCarrier G C).history.intermediate
          (z.1, z.2, k) := by
    have hsourceConnected : (historyOverlapGraph Y.history).Connected := by
      simpa [Y, interfaceLocalityLowerSOSCarrier, sosGrouping_componentHistory] using
        sosGrouping_singleComponent_connected G.history.lower C
    have htargetConnected : (historyOverlapGraph YT.history).Connected := by
      change (historyOverlapGraph
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          Y PC (interfaceLocalityLowerSOSCarrier_footprint G C) hψPC)).Connected
      exact (sosPositiveLocality_historyOverlapGraphIso
        (hφ := hφ) (hψ := hψ) Y PC
        (interfaceLocalityLowerSOSCarrier_footprint G C) hψPC).connected_iff.mp
        hsourceConnected
    have htargetIsolated :
        sosIndependentHistoryComponentHistory YT = YT.history := by
      change sosSelectedTwoStepHistory YT.history
        (fun D => D = YT.component) = YT.history
      exact sosGrouping_connectedIsolation_eq YT.history htargetConnected YT.component
    calc
      (sosIndependentHistoryComponentHistory (X C)).intermediate (z.1, z.2, k) =
          YT.history.intermediate (z.1, z.2, k) := by
        calc
          (sosIndependentHistoryComponentHistory (X C)).intermediate (z.1, z.2, k) =
              (sosIndependentHistoryComponentHistory YT).intermediate (z.1, z.2, k) := rfl
          _ = YT.history.intermediate (z.1, z.2, k) :=
            congrArg (fun h : twoStepHistory n Θ₁ Θ₂ ψ hψ =>
              h.intermediate (z.1, z.2, k)) htargetIsolated
      _ = (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) Y PC
          (interfaceLocalityLowerSOSCarrier_footprint G C) hψPC).history.intermediate
            (z.1, z.2, k) := rfl
      _ = Y.history.intermediate (z.1, z.2, k) := by
        change (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          Y PC (interfaceLocalityLowerSOSCarrier_footprint G C) hψPC).intermediate
            (z.1, z.2, k) = _
        exact htransport
  simpa [H, interfaceComponentsLowerHistoryTransport, I, X, hd, keepNew] using
    hglobal.trans (hglobalComponent.trans (htransport'.trans hsourceSelected))

/-- The assembled transported lower history retains the intermediate state on
every column carried by an actual lower component. -/
theorem interfaceMarkedGas_actualLower_assembled_intermediate_column
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (z : Square) (hq : columnReferenceFace (interfaceReferenceSurface M).1 z ∈
      historyFootprint a.history.lower C) (k : ℤ) :
    (interfaceComponentsLowerHistoryTransport (hψ := sosPhysicalImageReference_monotone N)
      a (interfaceProposedGroupFootprint a)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a ha hpatch)).intermediate (z.1, z.2, k) =
      a.history.lower.intermediate (z.1, z.2, k) := by
  have hC : C ∈ interfaceProposedLowerComponentFinset a := by
    obtain ⟨e, heC, _⟩ := Set.mem_iUnion₂.mp hq
    letI : Fintype (HistoryDefect a.history.lower) := Fintype.ofFinite _
    unfold interfaceProposedLowerComponentFinset
    apply Finset.mem_image.mpr
    exact ⟨e, Finset.mem_univ _, (SimpleGraph.ConnectedComponent.mem_supp_iff C e).mp heC⟩
  exact interfaceMarkedGas_lowerHistoryTransport_intermediate_column a
    (sosPhysicalImageReference_monotone N) _ _ _ C hC z hq k

/-- The assembled intermediate state has the same disagreement with its new reference
as the original intermediate state on every actual lower-component column. -/
theorem interfaceMarkedGas_actualLower_assembled_intermediate_disagreement
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (C : (historyOverlapGraph a.history.lower).ConnectedComponent)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (z : Square) (hq : columnReferenceFace (interfaceReferenceSurface M).1 z ∈
      historyFootprint a.history.lower C) (k : ℤ) :
    ((interfaceComponentsLowerHistoryTransport (hψ := sosPhysicalImageReference_monotone N)
      a (interfaceProposedGroupFootprint a)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a ha hpatch)).intermediate (z.1, z.2, k) ≠
      (interfaceReferenceSurface N).1 (z.1, z.2, k)) ↔
      a.history.lower.intermediate (z.1, z.2, k) ≠
        (interfaceReferenceSurface M).1 (z.1, z.2, k) := by
  have href := interfaceComponents_referenceColumn_eq (sosPhysicalImageReference_monotone M)
    (sosPhysicalImageReference_monotone N) (historyFootprint a.history.lower C)
    (interfaceMarkedGas_actualLower_footprint_subset_reference U hn M N β t g B hB a ha C hpatch)
    z hq k
  rw [interfaceMarkedGas_actualLower_assembled_intermediate_column U hn M N β t g B hB a ha C hpatch z hq k,
    ← href]

/-- The old-footprint part of the expanded input is preserved for each actual
atom under transport to the comparison reference. -/
theorem interfaceMarkedGas_actualExpandedInput_oldSupport_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let b := interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
    projectedFootprintTriangleSupport
      (interfaceBaseFootprintComponents b.history.lower b.history.verticalDefects b.component).1 =
    projectedFootprintTriangleSupport
      (interfaceBaseFootprintComponents a.history.lower a.history.verticalDefects a.component).1 := by
  dsimp only
  exact congrArg projectedFootprintTriangleSupport
    (interfaceComponentsTransportGroup_footprint a (sosPhysicalImageReference_monotone N) _ _ _)

/-- Isolating the unique base component of an atom retains both lower stages. -/
theorem interfaceMarkedGas_atom_restrictedLower
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRestrictedIntermediate G.history.lower G.history.verticalDefects
        (fun D => D = G.component) = G.history.lower.intermediate ∧
    interfaceRestrictedOutput G.history.lower G.history.verticalDefects
        (fun D => D = G.component) = G.history.lower.finalSurface := by
  let X := G.history
  let keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop :=
    fun D => D = G.component
  have hmem : ∀ d : InterfaceBaseObject X.lower X.verticalDefects,
      (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d = G.component :=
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
  exact ⟨hInt, hOutput⟩

/-- The expanded input of an actual atom uses its actual three stage changes. -/
theorem interfaceMarkedGas_actualExpandedInput_eq_stages
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (_hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (_ha : a ∈ B.1) :
    interfaceExpandedFootprintInput a.history a.component =
      projectedFootprintTriangleSupport
        (interfaceBaseFootprintComponents a.history.lower a.history.verticalDefects a.component).1 ∪
      projectCubeSet {c | a.history.lower.intermediate c ≠ (interfaceReferenceSurface M).1 c} ∪
      projectCubeSet {c | a.history.lower.finalSurface c ≠ (interfaceReferenceSurface M).1 c} ∪
      projectCubeSet {c | a.history.interface c ≠ (interfaceReferenceSurface M).1 c} := by
  unfold interfaceExpandedFootprintInput
  dsimp only
  rw [(interfaceMarkedGas_atom_restrictedLower a).1,
    (interfaceMarkedGas_atom_restrictedLower a).2, interfaceRestrictedInterface_atom]

/-- On every column in the neighborhood of an actual vertical defect, the
transported lower output has the same disagreement with its reference. -/
theorem interfaceMarkedGas_actualVertical_lower_disagreement
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (d : ↥a.history.verticalDefects) (z : Square)
    (hz : z ∈ nbhd2 (axisSupportLift 2 d.val.support)) (k : ℤ) :
    ((interfaceComponentsLowerHistoryTransport (hψ := sosPhysicalImageReference_monotone N)
      a (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)).finalSurface
        (z.1, z.2, k) ≠ (interfaceReferenceSurface N).1 (z.1, z.2, k)) ↔
      a.history.lower.finalSurface (z.1, z.2, k) ≠
        (interfaceReferenceSurface M).1 (z.1, z.2, k) := by
  have hq : columnReferenceFace (interfaceReferenceSurface M).1 z ∈
      interfaceProposedGroupFootprint a :=
    interfaceProposedGroup_verticalFootprint_subset a d
      (interfaceBaseAssignedFootprint_columnFace a.history.lower a.history.verticalDefects d z hz)
  have href := interfaceComponents_referenceColumn_eq (sosPhysicalImageReference_monotone M)
    (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a)
    (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
    z hq k
  have hout := interfaceComponentsLowerHistoryTransport_localAgreement a
    (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a)
    (Set.Subset.refl _)
    (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
    d z hz k
  rw [← hout, ← href]

/-- Both lower-stage disagreement sets are preserved on the union of the
actual lower-component columns. -/
theorem interfaceMarkedGas_actualLower_disagreements_on_component_union
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (z : Square) (hq : ∃ C, columnReferenceFace (interfaceReferenceSurface M).1 z ∈
      historyFootprint a.history.lower C) (k : ℤ) :
    let H := interfaceComponentsLowerHistoryTransport (hψ := sosPhysicalImageReference_monotone N)
      a (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
    (H.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface N).1 (z.1, z.2, k) ↔
      a.history.lower.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k)) ∧
    (H.finalSurface (z.1, z.2, k) ≠ (interfaceReferenceSurface N).1 (z.1, z.2, k) ↔
      a.history.lower.finalSurface (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k)) := by
  obtain ⟨C, hC⟩ := hq
  exact ⟨interfaceMarkedGas_actualLower_assembled_intermediate_disagreement U hn M N β t g B hB a ha C hpatch z hC k,
    interfaceMarkedGas_actualLower_assembled_final_disagreement U hn M N β t g B hB a ha C hpatch z hC k⟩

/-- A source lower-stage change is preserved by the actual transport. -/
theorem interfaceMarkedGas_actualLower_sourceChanges_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (z : Square) (k : ℤ) :
    let H := interfaceComponentsLowerHistoryTransport (hψ := sosPhysicalImageReference_monotone N)
      a (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
    (a.history.lower.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k) →
      H.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface N).1 (z.1, z.2, k)) ∧
    (a.history.lower.finalSurface (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k) →
      H.finalSurface (z.1, z.2, k) ≠ (interfaceReferenceSurface N).1 (z.1, z.2, k)) := by
  dsimp only
  constructor
  · intro hi
    obtain ⟨C, hC, _⟩ := sosColumnComponent a.history.lower z (Or.inl ⟨k, hi⟩)
    exact (interfaceMarkedGas_actualLower_assembled_intermediate_disagreement U hn M N β t g B hB a ha C hpatch z hC.1 k).mpr hi
  · intro hf
    have hc : (∃ j, a.history.lower.intermediate (z.1, z.2, j) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, j)) ∨
        (∃ j, a.history.lower.finalSurface (z.1, z.2, j) ≠ a.history.lower.intermediate (z.1, z.2, j)) := by
      by_cases hi : a.history.lower.intermediate (z.1, z.2, k) = (interfaceReferenceSurface M).1 (z.1, z.2, k)
      · exact Or.inr ⟨k, by simpa [hi] using hf⟩
      · exact Or.inl ⟨k, hi⟩
    obtain ⟨C, hC, _⟩ := sosColumnComponent a.history.lower z hc
    exact (interfaceMarkedGas_actualLower_assembled_final_disagreement U hn M N β t g B hB a ha C hpatch z hC.1 k).mpr hf

/-- A change in the transported lower history occurs on a source component column. -/
theorem interfaceMarkedGas_actualLower_targetComponent
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (z : Square)
    (hchange : (fun H : twoStepHistory n Θ₁ Θ₂ (interfaceReferenceSurface N)
        (sosPhysicalImageReference_monotone N) =>
      (∃ k, H.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface N).1 (z.1, z.2, k)) ∨
      (∃ k, H.finalSurface (z.1, z.2, k) ≠ H.intermediate (z.1, z.2, k)))
      (interfaceComponentsLowerHistoryTransport (hψ := sosPhysicalImageReference_monotone N)
        a (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
        (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch))) :
    ∃ C, columnReferenceFace (interfaceReferenceSurface M).1 z ∈
      historyFootprint a.history.lower C := by
  classical
  let P := interfaceProposedGroupFootprint a
  let hN := interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch
  let I := interfaceProposedLowerComponentFinset a
  let X := interfaceComponentsLowerComponentTransport (hψ := sosPhysicalImageReference_monotone N)
    a P (Set.Subset.refl _) hN
  let hd := interfaceComponentsLowerComponentTransport_pairwiseDisjoint
    (hψ := sosPhysicalImageReference_monotone N) a P (Set.Subset.refl _) hN
  let H := sosIndependentInsertedHistory I X hd
  obtain ⟨C, hC, _⟩ := sosColumnComponent H z hchange
  obtain ⟨i, hi⟩ := (sosGrouping_insertedComponent_bijective I X hd).2 C
  have hface : columnReferenceFace (interfaceReferenceSurface N).1 z ∈
      historyFootprint a.history.lower i.1 := by
    rw [← hi, sosGrouping_insertedComponent_rawFootprint I X hd i,
      interfaceComponentsLowerComponentTransport_footprint a P (Set.Subset.refl _) hN i.1] at hC
    exact hC.1
  obtain ⟨K, hK⟩ := (interfaceReferenceSurface M).property
  have hgraph := graphConfiguration_of_verticalAntitone (interfaceReferenceSurface M).1
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ K (interfaceReferenceSurface M).1 hK 2)
    (sosPhysicalImageReference_monotone M).2.2
  have hheight := (columnReferenceFace_mem_iff (interfaceReferenceSurface N).1
    (interfaceReferenceSurface M).1 hgraph z).mp (historyFootprint_subset _ _ hface)
  have heq : columnReferenceFace (interfaceReferenceSurface N).1 z =
      columnReferenceFace (interfaceReferenceSurface M).1 z := by
    simp [columnReferenceFace, hheight]
  exact ⟨i.1, heq ▸ hface⟩

/-- Both actual lower-stage disagreement predicates are invariant under transport. -/
theorem interfaceMarkedGas_actualLower_disagreements_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (z : Square) (k : ℤ) :
    let H := interfaceComponentsLowerHistoryTransport (hψ := sosPhysicalImageReference_monotone N)
      a (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
    (H.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface N).1 (z.1, z.2, k) ↔
      a.history.lower.intermediate (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k)) ∧
    (H.finalSurface (z.1, z.2, k) ≠ (interfaceReferenceSurface N).1 (z.1, z.2, k) ↔
      a.history.lower.finalSurface (z.1, z.2, k) ≠ (interfaceReferenceSurface M).1 (z.1, z.2, k)) := by
  dsimp only
  let H := interfaceComponentsLowerHistoryTransport (hψ := sosPhysicalImageReference_monotone N)
    a (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
    (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
  have hforward := interfaceMarkedGas_actualLower_sourceChanges_transport U hn M N β t g B hB a ha hpatch z k
  constructor
  · refine ⟨?_, hforward.1⟩
    intro hi
    have hC := interfaceMarkedGas_actualLower_targetComponent U hn M N β t g B hB a ha hpatch z (Or.inl ⟨k, hi⟩)
    exact (interfaceMarkedGas_actualLower_disagreements_on_component_union U hn M N β t g B hB a ha hpatch z hC k).1.mp hi
  · refine ⟨?_, hforward.2⟩
    intro hf
    have hc : (∃ j, H.intermediate (z.1, z.2, j) ≠ (interfaceReferenceSurface N).1 (z.1, z.2, j)) ∨
        (∃ j, H.finalSurface (z.1, z.2, j) ≠ H.intermediate (z.1, z.2, j)) := by
      by_cases hi : H.intermediate (z.1, z.2, k) = (interfaceReferenceSurface N).1 (z.1, z.2, k)
      · exact Or.inr ⟨k, by simpa [hi] using hf⟩
      · exact Or.inl ⟨k, hi⟩
    have hC := interfaceMarkedGas_actualLower_targetComponent U hn M N β t g B hB a ha hpatch z hc
    exact (interfaceMarkedGas_actualLower_disagreements_on_component_union U hn M N β t g B hB a ha hpatch z hC k).2.mp hf

/-- The projected intermediate and final lower-stage change sets are preserved. -/
theorem interfaceMarkedGas_actualLower_projectedChanges_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let H := interfaceComponentsLowerHistoryTransport (hψ := sosPhysicalImageReference_monotone N)
      a (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
    projectCubeSet {c | H.intermediate c ≠ (interfaceReferenceSurface N).1 c} =
      projectCubeSet {c | a.history.lower.intermediate c ≠ (interfaceReferenceSurface M).1 c} ∧
    projectCubeSet {c | H.finalSurface c ≠ (interfaceReferenceSurface N).1 c} =
      projectCubeSet {c | a.history.lower.finalSurface c ≠ (interfaceReferenceSurface M).1 c} := by
  dsimp only
  constructor <;> apply congrArg projectCubeSet <;> ext c
  · rcases c with ⟨x, y, k⟩
    exact (interfaceMarkedGas_actualLower_disagreements_transport U hn M N β t g B hB a ha hpatch (x, y) k).1
  · rcases c with ⟨x, y, k⟩
    exact (interfaceMarkedGas_actualLower_disagreements_transport U hn M N β t g B hB a ha hpatch (x, y) k).2

/-- The old support and the two lower-stage contributions to the expanded input
are equal for an actual atom and its transported atom. -/
theorem interfaceMarkedGas_actualExpandedInput_lower_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let b := interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
    projectedFootprintTriangleSupport
        (interfaceBaseFootprintComponents b.history.lower b.history.verticalDefects b.component).1 ∪
      projectCubeSet {c | b.history.lower.intermediate c ≠ (interfaceReferenceSurface N).1 c} ∪
      projectCubeSet {c | b.history.lower.finalSurface c ≠ (interfaceReferenceSurface N).1 c} =
    projectedFootprintTriangleSupport
        (interfaceBaseFootprintComponents a.history.lower a.history.verticalDefects a.component).1 ∪
      projectCubeSet {c | a.history.lower.intermediate c ≠ (interfaceReferenceSurface M).1 c} ∪
      projectCubeSet {c | a.history.lower.finalSurface c ≠ (interfaceReferenceSurface M).1 c} := by
  dsimp only
  have hbase := interfaceMarkedGas_actualExpandedInput_oldSupport_transport U hn M N β t g B hB a ha hpatch
  have hstages := interfaceMarkedGas_actualLower_projectedChanges_transport U hn M N β t g B hB a ha hpatch
  change _ ∪ projectCubeSet {c | (interfaceComponentsLowerHistoryTransport
    (hψ := sosPhysicalImageReference_monotone N) a (interfaceProposedGroupFootprint a)
    (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)).intermediate c ≠ _} ∪
    projectCubeSet {c | (interfaceComponentsLowerHistoryTransport
    (hψ := sosPhysicalImageReference_monotone N) a (interfaceProposedGroupFootprint a)
    (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)).finalSurface c ≠ _} = _
  rw [hbase, hstages.1, hstages.2]

/-- The final interface disagreement is preserved by actual atom transport. -/
theorem interfaceMarkedGas_actualInterface_disagreement_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N))
    (c : Cube) :
    let b := interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
    b.history.interface c ≠ (interfaceReferenceSurface N).1 c ↔
      a.history.interface c ≠ (interfaceReferenceSurface M).1 c := by
  classical
  let P := interfaceProposedGroupFootprint a
  let hN := interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch
  let b := interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N) P (Set.Subset.refl _) hN
  change b.history.interface c ≠ _ ↔ _
  by_cases hs : ∃ d ∈ a.history.verticalDefects, axisPlanePoint 2 c ∈ axisSupportLift 2 d.support
  · obtain ⟨d, hd, hc⟩ := hs
    let e : ↥a.history.verticalDefects := ⟨d, hd⟩
    let f := interfaceComponentsTransportVerticalDefect a (sosPhysicalImageReference_monotone N) P (Set.Subset.refl _) hN e
    have hf : f ∈ b.history.verticalDefects := by
      change f ∈ interfaceComponentsTransportVerticalFamily a (sosPhysicalImageReference_monotone N) P (Set.Subset.refl _) hN
      exact Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
    have hfc : axisPlanePoint 2 c ∈ axisSupportLift 2 f.support := by
      simpa [f] using hc
    have hnew : b.history.interface c = f.configuration c := by
      rw [b.history.interfaceIsPatch]
      exact combineAxisDefectFamily_eq_on_support _ _ f hf c hfc
    have hold : a.history.interface c = d.configuration c := by
      rw [a.history.interfaceIsPatch]
      exact combineAxisDefectFamily_eq_on_support _ _ d hd c hc
    have hcfg : f.configuration c = d.configuration c := by
      change rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 a.history.lower.finalSurface))
        (sosPositiveLocality_singletonSeparated d) _ c = d.configuration c
      exact rebaseAxisDefectPatch_eq_on_support _ _ _ d (by simp) c hc
    let z : Square := axisPlanePoint 2 c
    have hz : z ∈ nbhd2 (axisSupportLift 2 d.support) :=
      mem_nbhd2_of_sqStarDist_le hc (by simp [z, sqStarDist_eq_supDist])
    have hq : columnReferenceFace (interfaceReferenceSurface M).1 z ∈ P :=
      interfaceProposedGroup_verticalFootprint_subset a e
        (interfaceBaseAssignedFootprint_columnFace a.history.lower a.history.verticalDefects e z hz)
    have href := interfaceComponents_referenceColumn_eq (sosPhysicalImageReference_monotone M)
      (sosPhysicalImageReference_monotone N) P hN z hq c.2.2
    rw [hnew, hold, hcfg]
    simpa [z, axisPlanePoint] using congrArg (fun v => d.configuration c ≠ v) href.symm
  · have hnewOff : ∀ d ∈ b.history.verticalDefects, axisPlanePoint 2 c ∉ axisSupportLift 2 d.support := by
      intro d hd hc
      change d ∈ interfaceComponentsTransportVerticalFamily a (sosPhysicalImageReference_monotone N) P (Set.Subset.refl _) hN at hd
      rcases Finset.mem_image.mp hd with ⟨e, _, rfl⟩
      exact hs ⟨e.val, e.property, by simpa using hc⟩
    rw [b.history.interfaceIsPatch, a.history.interfaceIsPatch,
      combineAxisDefectFamily_eq_off_support _ _ c hnewOff,
      combineAxisDefectFamily_eq_off_support _ _ c (by intro d hd hc; exact hs ⟨d, hd, hc⟩)]
    simpa [b, interfaceComponentsTransportGroup, interfaceComponentsTransportCompleteHistory,
      interfaceComponentsTransportLowerHistory, axisPlanePoint] using
      (interfaceMarkedGas_actualLower_disagreements_transport U hn M N β t g B hB a ha hpatch
        (c.1, c.2.1) c.2.2).2

/-- The full pre-closure expanded input is preserved for an actual atom. -/
theorem interfaceMarkedGas_actualExpandedInput_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let b := interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
    interfaceExpandedFootprintInput b.history b.component =
      interfaceExpandedFootprintInput a.history a.component := by
  dsimp only
  let b := interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
  change interfaceExpandedFootprintInput b.history b.component = _
  have hi : projectCubeSet {c | b.history.interface c ≠ (interfaceReferenceSurface N).1 c} =
      projectCubeSet {c | a.history.interface c ≠ (interfaceReferenceSurface M).1 c} := by
    apply congrArg projectCubeSet
    ext c
    exact interfaceMarkedGas_actualInterface_disagreement_transport U hn M N β t g B hB a ha hpatch c
  have hlower := interfaceMarkedGas_actualExpandedInput_lower_transport U hn M N β t g B hB a ha hpatch
  unfold interfaceExpandedFootprintInput
  dsimp only
  rw [(interfaceMarkedGas_atom_restrictedLower b).1, (interfaceMarkedGas_atom_restrictedLower b).2,
    interfaceRestrictedInterface_atom, (interfaceMarkedGas_atom_restrictedLower a).1,
    (interfaceMarkedGas_atom_restrictedLower a).2, interfaceRestrictedInterface_atom]
  rw [hlower, hi]

/-- The quotient expanded pattern of an actual atom is reference independent. -/
theorem interfaceMarkedGas_actualExpandedPattern_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (a : InterfaceAtomOf M) (ha : a ∈ B.1)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let b := interfaceComponentsTransportGroup a (sosPhysicalImageReference_monotone N)
      (interfaceProposedGroupFootprint a) (Set.Subset.refl _)
      (interfaceMarkedGas_actualAtom_footprint_subset_reference U hn M N β t g B hB a ha hpatch)
    interfacePerturbedExpandedPattern b = interfacePerturbedExpandedPattern a := by
  dsimp only
  apply Finset.coe_injective
  simp only [interfacePerturbedExpandedPattern, Set.Finite.coe_toFinset]
  change quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
    interfaceReferenceTilingClosure (interfaceReferenceSurface N).1
      (interfaceExpandedFootprintInput _ _) = _
  rw [interfaceMarkedGas_actualExpandedInput_transport U hn M N β t g B hB a ha hpatch]
  exact (interfaceMarkedGas_actualExpandedClosure_transport U hn M N β t g B hB a ha hpatch).symm

/-- The union expanded pattern of the actual atom family is preserved. -/
theorem interfaceMarkedGas_actualFamily_expandedPattern_transport
    {C₀ : ℕ} (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+}
    (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (β t : ℝ)
    (g : (interfaceMarkedGasData U hn M β t).Config)
    (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
    (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
      interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)) :
    let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
      (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
      (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
        U hn M N β t g B hB a.val a.property hpatch)
    interfaceExpandedComponentPattern M B.1 = interfaceExpandedComponentPattern N (B.1.attach.image f) := by
  classical
  dsimp only
  ext q
  simp only [interfaceExpandedComponentPattern, EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion,
    Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨a, ha, hq⟩
    refine ⟨_, ⟨⟨a, ha⟩, rfl⟩, ?_⟩
    rw [interfaceMarkedGas_actualExpandedPattern_transport U hn M N β t g B hB a ha hpatch]
    exact hq
  · rintro ⟨_, ⟨a, rfl⟩, hq⟩
    refine ⟨a.val, a.property, ?_⟩
    rw [interfaceMarkedGas_actualExpandedPattern_transport U hn M N β t g B hB a.val a.property hpatch] at hq
    exact hq

/-- At the source scales, actual witness enlargement is transported between references. -/
theorem interfaceMarkedGas_actualWitness_enlargement_transport :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (M N : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (t : ℝ) (g : (interfaceMarkedGasData U hn M β t).Config)
        (B : InterfaceGasComp M) (hB : Sum.inl B ∈ g.support)
        (hpatch : (interfaceMarkedGasData U hn M β t).pattern g ⊆
          interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface N)),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        let f := fun a : ↥B.1 => interfaceComponentsTransportGroup a.val
          (sosPhysicalImageReference_monotone N) (interfaceProposedGroupFootprint a.val)
          (Set.Subset.refl _) (interfaceMarkedGas_actualAtom_footprint_subset_reference
            U hn M N β t g B hB a.val a.property hpatch)
        interfaceWitnessEnlargement U β M B.1 = interfaceWitnessEnlargement U β N (B.1.attach.image f) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceMarkedGas_actualWitness_enlargement_eq_of_expandedPattern_large
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn M N t g B hB hpatch hsys
  exact hβ₀ U β hβ hn M N t g B hB hpatch hsys
    (interfaceMarkedGas_actualFamily_expandedPattern_transport U hn M N β t g B hB hpatch)

end
end TiltedIsing.Impl.Interface
