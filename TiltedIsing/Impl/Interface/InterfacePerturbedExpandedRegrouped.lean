-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprints
public import TiltedIsing.Impl.Interface.InterfacePerturbedFootprintExpanded
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetHistoryEquiv

/-! # The regrouped expanded sum is the sum over windowed complete histories

See Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`] ("The sum of `e^{-tE}` over compatible families with all `Q ⊂ W` is at most `exp(ε_t^I |W|)`").
The carrier of that sum is `InterfaceExpandedCompatibleComponentCollection W`: finite
collections of isolated base groups with disjoint old footprints and `Q_G ⊆ W` for each member.
Complete histories and collections are identified by independent insertion and deletion
(`interfaceBudgetCompatibleCollectionHistoryEquiv`). Since the expanded footprint of a base
component of a history is by definition computed from its isolated reconstruction
(`interfacePerturbedExpandedFootprint_determinedByPattern`, the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]), the expanded footprint of a
component of the inserted history is that of the isolated group, so the bijection restricts to a
bijection between the regrouped carrier and the complete histories whose expanded footprints lie in
`W` (`CompleteInterfaceHistory.ExpandedFootprintsIn`), with weight `e^{-t E}`. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- All components of a history with a single retained group belong to that group. -/
theorem interfaceProposedGroup_keep_eq_all
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    (fun E => E = G.component) = fun _ => True := by
  funext E
  apply propext
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨d, hd⟩ := E.exists_rep
  exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hd (G.everyMemberBelongs d)

/-- The expanded footprint of the isolated group of a base component is the expanded footprint of
that component (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`], locality). -/
theorem interfaceExpandedFootprint_isolatedGroup
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceExpandedFootprint (interfaceBudgetIsolatedGroup X C).history
        (interfaceBudgetIsolatedGroup X C).component = interfaceExpandedFootprint X C := by
  set G := interfaceBudgetIsolatedGroup X C with hG
  have hGh : G.history = interfaceBudgetIsolatedHistory X C := rfl
  have hdata := Classical.choose_spec
    (interfaceComponents_independentDeletion_innerData X (fun D => D = C))
  have hkeep := interfaceProposedGroup_keep_eq_all G
  symm
  apply interfacePerturbedExpandedFootprint_determinedByPattern
  · exact (interfaceBudgetIsolatedGroup_footprint_eq_component X C).symm
  · rw [hkeep, interfaceRestrictedIntermediate_all]
    exact hdata.2.1.symm
  · rw [hkeep, interfaceRestrictedOutput_all]
    exact hdata.2.2.2.1.symm
  · rw [hkeep, interfaceRestrictedInterface_all]
    exact hdata.2.2.2.2.2.1.symm

/-- Membership of a component in the finite family of base components used for decomposition. -/
theorem mem_interfaceBudgetBaseComponents
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    C ∈ interfaceBudgetBaseComponents X := by
  unfold interfaceBudgetBaseComponents
  simp

/-- The regrouped restriction `Q_G ⊆ W` for every member of the collection of a history is the
expanded-footprint restriction of the history. -/
theorem interfaceBudgetDecomposeGroups_expanded_iff
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    (∀ G ∈ interfaceBudgetDecomposeGroups X,
      interfaceProposedGroupExpandedProjectedFootprint G ⊆ (W : Set _)) ↔
      X.ExpandedFootprintsIn (W : Set _) := by
  constructor
  · intro h C
    have := h _ (Finset.mem_image_of_mem _ (mem_interfaceBudgetBaseComponents X C))
    unfold interfaceProposedGroupExpandedProjectedFootprint interfaceExpandedFootprintProjected at this
    rwa [interfaceExpandedFootprint_isolatedGroup] at this
  · intro h G hG
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hG
    unfold interfaceProposedGroupExpandedProjectedFootprint interfaceExpandedFootprintProjected
    rw [interfaceExpandedFootprint_isolatedGroup]
    exact h C

/-- For a compatible collection, the regrouped restriction `Q_G ⊆ W` is the expanded-footprint
restriction of its inserted complete history. -/
theorem interfaceBudgetCollection_expanded_iff
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    (∀ G ∈ S.1, interfaceProposedGroupExpandedProjectedFootprint G ⊆ (W : Set _)) ↔
      (interfaceBudgetCompatibleCollectionHistoryEquiv (φ := φ) (hφ := hφ) W S).1.ExpandedFootprintsIn
        (W : Set _) := by
  have hS : S.1 = interfaceBudgetDecomposeGroups (interfaceBudgetComposeHistory W S) :=
    (congrArg Subtype.val (interfaceBudgetDecomposeCompose_collection W S)).symm
  change _ ↔ (interfaceBudgetComposeHistory W S).ExpandedFootprintsIn (W : Set _)
  rw [← interfaceBudgetDecomposeGroups_expanded_iff W (interfaceBudgetComposeHistory W S)]
  constructor
  · intro h G hG
    exact h G (hS ▸ hG)
  · intro h G hG
    exact h G (hS ▸ hG)

/-- The regrouped expanded collections in `W` are equivalent to the complete histories whose
expanded footprints lie in `W`. -/
noncomputable def interfaceExpandedCollectionHistoryEquiv
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    @InterfaceExpandedCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W ≃
      {X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ // X.ExpandedFootprintsIn (W : Set _)} :=
  (Equiv.subtypeEquiv (interfaceBudgetCompatibleCollectionHistoryEquiv (φ := φ) (hφ := hφ) W)
    (fun S => interfaceBudgetCollection_expanded_iff W S)).trans
    (Equiv.subtypeSubtypeEquivSubtype
      (p := fun X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ => X.FootprintsIn (W : Set _))
      (q := fun X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ => X.ExpandedFootprintsIn (W : Set _))
      (fun {_} hX => CompleteInterfaceHistory.FootprintsIn_of_expanded hX))

/-- The equivalence preserves the Boltzmann weight: the collection weight is `e^{-tE}` of the
inserted history. -/
theorem interfaceExpandedCollectionHistoryEquiv_weight (t : ℝ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceExpandedCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    interfaceCompatibleComponentCollectionWeight t S.1.1 =
      ENNReal.ofReal (Real.exp (-t * (interfaceExpandedCollectionHistoryEquiv W S).1.excess)) := by
  unfold interfaceCompatibleComponentCollectionWeight
  rw [← interfaceBudgetCompatibleCollectionHistoryEquiv_energy W S.1]
  have h : (interfaceExpandedCollectionHistoryEquiv W S).1 =
      (interfaceBudgetCompatibleCollectionHistoryEquiv (φ := φ) (hφ := hφ) W S.1).1 := by
    simp [interfaceExpandedCollectionHistoryEquiv]
  rw [h]

/-- **The regrouped sum is the windowed complete-history sum** (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem interfaceExpandedCollection_tsum_eq_history_tsum (t : ℝ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    (∑' S : @InterfaceExpandedCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W,
      interfaceCompatibleComponentCollectionWeight t S.1.1) =
      ∑' X : {X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ // X.ExpandedFootprintsIn (W : Set _)},
        ENNReal.ofReal (Real.exp (-t * X.1.excess)) := by
  rw [← (interfaceExpandedCollectionHistoryEquiv W).tsum_eq]
  exact tsum_congr (interfaceExpandedCollectionHistoryEquiv_weight t W)

end
end TiltedIsing.Impl.Interface
end

/-!
## The regrouped expanded sum (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`])

```lean
theorem interfaceExpandedCollection_tsum_eq_history_tsum (t : ℝ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    (∑' S : @InterfaceExpandedCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W,
      interfaceCompatibleComponentCollectionWeight t S.1.1) =
      ∑' X : {X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ // X.ExpandedFootprintsIn (W : Set _)},
        ENNReal.ofReal (Real.exp (-t * X.1.excess))
```

* Source: the sum of `e^{-tE}` over the compatible families of expanded components with all `Q ⊂ W`
  (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). The Lean carrier of that sum is the flattened carrier
  `InterfaceExpandedCompatibleComponentCollection W` (collections of isolated base groups with disjoint
  projected old footprints and `Q_G ⊆ W`; the flattening is the one used by
  `interfacePerturbedExpandedFootprint_regroupedBudget`). The overlap regrouping into expanded components
  is not a further restriction of the sum.
* Quantifier order: `n Θ₁ Θ₂`, final reference `φ` (monotone), inverse temperature `t` (any real), finite
  window `W`; no premise.
* Proof: `interfaceBudgetCompatibleCollectionHistoryEquiv` (independent insertion/deletion, the proof of Lemma 3.24 [`lem:interface-components`]),
  restricted to the subtype `Q ⊆ W` by `interfaceBudgetCollection_expanded_iff`, which rests on
  `interfaceExpandedFootprint_isolatedGroup` (the expanded footprint of the isolated group of a base
  component is that of the component, by `interfacePerturbedExpandedFootprint_determinedByPattern`, the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]);
  weights by `interfaceBudgetCompatibleCollectionHistoryEquiv_energy`.
-/

