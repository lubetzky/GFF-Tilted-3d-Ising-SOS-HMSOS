-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedFootprintComparison

/-! # The expanded footprints of a physical history agree with those of its cylinder image

Continuation of `InterfacePerturbedFootprintComparison.lean` (§3.3.6 [`sec:interface-perturbed-projected-history`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). The retained groups of the isolated reconstruction of a base component `C` are
transported along `physDefectEquiv`, the three recomputed configurations agree
(`combineCylAxisDefectFamily_map` for the physical cylinder, `combineCylAxisDefectFamily_transport`
for the equality of ranges, and the same for the rebased patches), so that
`cylInterfaceExpandedFootprint (physicalCylImage h X)` of the corresponding component is
`interfaceExpandedFootprint X C` (`physExpandedFootprint`). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

/-- Filtering a finite set by a predicate on its subtype commutes with relabelling by an equivalence
whose induced bijection of subtypes intertwines the predicates. -/
theorem filter_exists_map_equiv {γ δ : Type*} (e : γ ≃ δ) (s : Finset γ) (t : Finset δ)
    (hst : ∀ d, d ∈ t ↔ e.symm d ∈ s) (k : ↥s → Prop) (k' : ↥t → Prop)
    (hk : ∀ (a : γ) (ha : a ∈ s) (hd : e a ∈ t), k' ⟨e a, hd⟩ ↔ k ⟨a, ha⟩) :
    t.filter (fun d => ∃ hd : d ∈ t, k' ⟨d, hd⟩) =
      (s.filter (fun a => ∃ ha : a ∈ s, k ⟨a, ha⟩)).map e.toEmbedding := by
  ext d
  obtain ⟨a, rfl⟩ := e.surjective d
  simp only [Finset.mem_map_equiv, Finset.mem_filter, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨hdt, hd, hk'⟩
    have ha : a ∈ s := by simpa using (hst (e a)).mp hdt
    exact ⟨ha, ha, (hk a ha hdt).mp hk'⟩
  · rintro ⟨ha, ha', hka⟩
    have hdt : e a ∈ t := (hst (e a)).mpr (by simpa using ha)
    exact ⟨hdt, hdt, (hk a ha hdt).mpr hka⟩

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
  {Λ : Type} [AddCommGroup Λ] {P' : Λ →+ Cube}
  (h : (physicalPeriods n Θ₁ Θ₂).range = P'.range)
  (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)

/-- Patch combination of a family of the cylinder of `P'` that is the image of a physical family. -/
theorem physCombine {i : Fin 3} {σ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i σ)) (hF : AxisDefectFamilySeparated F)
    (F' : Finset (CylAxisDefect P' i σ)) (hF' : CylAxisDefectFamilySeparated F')
    (hFF : F' = F.map (physDefectEquiv h i σ).toEmbedding) (c : Cube) :
    combineCylAxisDefectFamily P' i σ F' hF' c = combineAxisDefectFamily n Θ₁ Θ₂ i σ F hF c := by
  have h1 : F' = (F.map (axisDefectCylEquiv i σ).toEmbedding).map
      (cylAxisDefectTransportEquiv h i σ).toEmbedding := by
    rw [hFF, map_map_equiv]
    rfl
  rw [combineCylAxisDefectFamily_congr h1 hF'
      (cylAxisDefectFamilySeparated_transport h _ (cylAxisDefectFamilySeparated_map F hF)) c,
    combineCylAxisDefectFamily_transport h _ (cylAxisDefectFamilySeparated_map F hF) c,
    combineCylAxisDefectFamily_map F hF c]

/-- Rebased patches of images of physical families agree. -/
theorem physRebase {i : Fin 3} {σ : Cube → Bool}
    (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i σ)) (hF : AxisDefectFamilySeparated F)
    (F' : Finset (CylAxisDefect P' i σ)) (hF' : CylAxisDefectFamilySeparated F')
    (hFF : F' = F.map (physDefectEquiv h i σ).toEmbedding) (τ' : Cube → Bool) (c : Cube) :
    rebaseCylAxisDefectPatch F' hF' τ' c = rebaseAxisDefectPatch F hF τ' c := by
  have hcond : (∃ d ∈ F', axisPlanePoint i c ∈ cylAxisSupportLift P' i d.support) ↔
      (∃ d ∈ F, axisPlanePoint i c ∈ axisSupportLift i d.support) := by
    constructor
    · rintro ⟨d', hd', hc⟩
      rw [hFF] at hd'
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hd'
      change axisPlanePoint i c ∈ cylAxisSupportLift P' i (physDefectEquiv h i σ d).support at hc
      exact ⟨d, hd, by rwa [physDefectEquiv_lift] at hc⟩
    · rintro ⟨d, hd, hc⟩
      refine ⟨physDefectEquiv h i σ d, ?_, by rw [physDefectEquiv_lift]; exact hc⟩
      rw [hFF]
      exact Finset.mem_map_of_mem _ hd
  unfold rebaseCylAxisDefectPatch rebaseAxisDefectPatch
  by_cases hc : ∃ d ∈ F, axisPlanePoint i c ∈ axisSupportLift i d.support
  · rw [if_pos hc, if_pos (hcond.mpr hc)]
    exact physCombine h F hF F' hF' hFF c
  · rw [if_neg hc, if_neg (fun hh => hc (hcond.mp hh))]

variable (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)

theorem physRetainedOuter :
    cylInterfaceRetainedOuterDefects (physicalCylImage h X).lower
        (physicalCylImage h X).verticalDefects
        (fun D => D = (physBaseGraphIso h X).connectedComponentEquiv C) =
      (interfaceRetainedOuterDefects X.lower X.verticalDefects (fun D => D = C)).map
        (physDefectEquiv h 0 φ.1).toEmbedding := by
  unfold cylInterfaceRetainedOuterDefects interfaceRetainedOuterDefects
  refine filter_exists_map_equiv (physDefectEquiv h 0 φ.1) _ _ (mem_physOuter h X)
    (fun x => (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects (Sum.inl x)) = C)
    (fun x => (cylInterfaceBaseOverlapGraph (physicalCylImage h X).lower
      (physicalCylImage h X).verticalDefects).connectedComponentMk
      (cylInterfaceLowerBaseObject (physicalCylImage h X).lower
        (physicalCylImage h X).verticalDefects (Sum.inl x)) =
          (physBaseGraphIso h X).connectedComponentEquiv C) ?_
  intro a ha hd
  exact (physBaseGraphIso h X).connectedComponentEquiv.apply_eq_iff_eq (x := (interfaceBaseOverlapGraph
    X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects (Sum.inl ⟨a, ha⟩))) (y := C)

theorem physRetainedInner :
    cylInterfaceRetainedInnerDefects (physicalCylImage h X).lower
        (physicalCylImage h X).verticalDefects
        (fun D => D = (physBaseGraphIso h X).connectedComponentEquiv C) =
      (interfaceRetainedInnerDefects X.lower X.verticalDefects (fun D => D = C)).map
        (physDefectEquiv h 1 X.lower.intermediate).toEmbedding := by
  unfold cylInterfaceRetainedInnerDefects interfaceRetainedInnerDefects
  refine filter_exists_map_equiv (physDefectEquiv h 1 X.lower.intermediate) _ _ (mem_physInner h X)
    (fun x => (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects (Sum.inr x)) = C)
    (fun x => (cylInterfaceBaseOverlapGraph (physicalCylImage h X).lower
      (physicalCylImage h X).verticalDefects).connectedComponentMk
      (cylInterfaceLowerBaseObject (physicalCylImage h X).lower
        (physicalCylImage h X).verticalDefects (Sum.inr x)) =
          (physBaseGraphIso h X).connectedComponentEquiv C) ?_
  intro a ha hd
  exact (physBaseGraphIso h X).connectedComponentEquiv.apply_eq_iff_eq (x := (interfaceBaseOverlapGraph
    X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects (Sum.inr ⟨a, ha⟩))) (y := C)

theorem physRetainedVertical :
    cylInterfaceRetainedVerticalDefects (physicalCylImage h X)
        (fun D => D = (physBaseGraphIso h X).connectedComponentEquiv C) =
      (interfaceRetainedVerticalDefects X (fun D => D = C)).map
        (physDefectEquiv h 2 X.lower.finalSurface).toEmbedding := by
  unfold cylInterfaceRetainedVerticalDefects interfaceRetainedVerticalDefects
  refine filter_exists_map_equiv (physDefectEquiv h 2 X.lower.finalSurface) _ _ (mem_physVert h X)
    (fun x => (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (Sum.inr x) = C)
    (fun x => (cylInterfaceBaseOverlapGraph (physicalCylImage h X).lower
      (physicalCylImage h X).verticalDefects).connectedComponentMk (Sum.inr x) =
          (physBaseGraphIso h X).connectedComponentEquiv C) ?_
  intro a ha hd
  exact (physBaseGraphIso h X).connectedComponentEquiv.apply_eq_iff_eq (x := (interfaceBaseOverlapGraph
    X.lower X.verticalDefects).connectedComponentMk (Sum.inr ⟨a, ha⟩)) (y := C)

theorem physRestrictedIntermediate :
    cylInterfaceRestrictedIntermediate (physicalCylImage h X).lower
        (physicalCylImage h X).verticalDefects
        (fun D => D = (physBaseGraphIso h X).connectedComponentEquiv C) =
      interfaceRestrictedIntermediate X.lower X.verticalDefects (fun D => D = C) := by
  funext c
  unfold cylInterfaceRestrictedIntermediate interfaceRestrictedIntermediate
  exact physCombine h _ _ _ _ (physRetainedOuter h X C) c

theorem physRestrictedOutput :
    cylInterfaceRestrictedOutput (physicalCylImage h X).lower
        (physicalCylImage h X).verticalDefects
        (fun D => D = (physBaseGraphIso h X).connectedComponentEquiv C) =
      interfaceRestrictedOutput X.lower X.verticalDefects (fun D => D = C) := by
  funext c
  unfold cylInterfaceRestrictedOutput interfaceRestrictedOutput
  rw [physRestrictedIntermediate h X C]
  exact physRebase h _ _ _ _ (physRetainedInner h X C) _ c

theorem physRestrictedInterface :
    cylInterfaceRestrictedInterface (physicalCylImage h X)
        (fun D => D = (physBaseGraphIso h X).connectedComponentEquiv C) =
      interfaceRestrictedInterface X (fun D => D = C) := by
  funext c
  unfold cylInterfaceRestrictedInterface interfaceRestrictedInterface
  rw [physRestrictedOutput h X C]
  exact physRebase h _ _ _ _ (physRetainedVertical h X C) _ c

/-- **Expanded footprints agree** (§3.3.6 [`sec:interface-perturbed-projected-history`]): the expanded footprint of
a base component `C` of a physical complete history is the expanded footprint, on the cylinder of
`P'`, of the corresponding base component of its image. -/
theorem physExpandedFootprint :
    cylInterfaceExpandedFootprint (physicalCylImage h X)
        ((physBaseGraphIso h X).connectedComponentEquiv C) =
      interfaceExpandedFootprint X C := by
  unfold cylInterfaceExpandedFootprint interfaceExpandedFootprint
  dsimp only
  rw [physRestrictedIntermediate h X C, physRestrictedOutput h X C,
    physRestrictedInterface h X C, ← physBaseOldFootprint h X C]

/-- The expanded footprints of the components of the image are exactly those of the physical
history. -/
theorem physExpandedRange :
    Set.range (cylInterfaceExpandedFootprint (physicalCylImage h X)) =
      Set.range (interfaceExpandedFootprint X) := by
  ext F
  constructor
  · rintro ⟨C', rfl⟩
    obtain ⟨C, rfl⟩ := (physBaseGraphIso h X).connectedComponentEquiv.surjective C'
    exact ⟨C, (physExpandedFootprint h X C).symm⟩
  · rintro ⟨C, rfl⟩
    exact ⟨_, physExpandedFootprint h X C⟩

/-- The physical analogue of `CylCompleteHistory.ExpandedFootprintsIn`: the physical orbit of the
expanded footprint of every base component lies in `W`. -/
def CompleteInterfaceHistory.ExpandedFootprintsIn
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) : Prop :=
  ∀ C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent,
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' interfaceExpandedFootprint X C ⊆ W

/-- Expanded footprints in `W` imply the old-footprint restriction `FootprintsIn W` of the physical
carrier (the expanded footprint contains the old one, §3.3.6 [`sec:interface-perturbed-projected-history`]). -/
theorem CompleteInterfaceHistory.FootprintsIn_of_expanded
    {X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ}
    {W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))}
    (hX : X.ExpandedFootprintsIn W) : X.FootprintsIn W :=
  fun C => (Set.image_mono (interfaceExpandedFootprint_old_subset X C)).trans (hX C)

/-- **The window restriction is respected.** For windows `W` of the cylinder of `P'` and `Wp` of the
physical cylinder cutting out the same sets of common-lift faces, the image of `X` has all expanded
footprints in `W` if and only if `X` has all expanded footprints in `Wp`. -/
theorem physicalCylImage_expandedFootprintsIn_iff (W : Set (CylOrientedFace P'))
    (Wp : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : ∀ q : OrientedReferenceFace, cylOrientedFace P' q ∈ W ↔
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈ Wp) :
    (physicalCylImage h X).ExpandedFootprintsIn W ↔ X.ExpandedFootprintsIn Wp := by
  have key : ∀ F : Set OrientedReferenceFace, cylOrientedFace P' '' F ⊆ W ↔
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) '' F ⊆ Wp := by
    intro F
    rw [Set.image_subset_iff, Set.image_subset_iff]
    exact Iff.intro (fun hh q hq => (hW q).mp (hh hq)) (fun hh q hq => (hW q).mpr (hh hq))
  constructor
  · intro hX C
    rw [← key, ← physExpandedFootprint h X C]
    exact hX _
  · intro hX C'
    obtain ⟨C, rfl⟩ := (physBaseGraphIso h X).connectedComponentEquiv.surjective C'
    rw [key, physExpandedFootprint]
    exact hX C

end
end TiltedIsing.Impl.Interface
end
