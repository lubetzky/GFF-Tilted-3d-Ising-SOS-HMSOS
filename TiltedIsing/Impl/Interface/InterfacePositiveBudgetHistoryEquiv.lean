-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetRoundTrip
public import TiltedIsing.Impl.Interface.InterfaceComponentsLocalEncoding

/-! # Complete history and compatible component collection equivalence

The component collection and the complete histories with assigned footprints in `W` are
identified by independent insertion and overlap-component deletion
(the proof of Lemma 3.24 [`lem:interface-components`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The inserted history's isolated group at the component indexed by `i` is the original input
group. The lower identity uses selected outer/intermediate patches and identifies each rebased
inner state by its support and supported values. The third-stage states then follow by the same
support/value argument (the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetInsertedGroup_eq
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j)))
    (i : {i // i ∈ I}) :
    let L := interfaceProposedLowerInsertedHistory I G hgroups
    let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
    let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
    interfaceBudgetIsolatedGroup H
      (interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i) = G i.1 := by
  classical
  dsimp only
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
  let C := interfaceBudgetInsertedBaseComponentsEquiv I G hgroups i
  let Y := interfaceBudgetIsolatedGroup H C
  have hLower : Y.history.lower = (G i.1).history.lower :=
    interfaceBudgetInsertedGroup_lowerHistory_eq I G hgroups i
  have hHistory : Y.history = (G i.1).history := by
    change interfaceBudgetIsolatedHistory H C = (G i.1).history
    exact interfaceBudgetInsertedGroup_history_eq_of_lower I G hgroups i hLower
  let hObjectType := congrArg InterfaceBaseObjectCarrierOfHistory hHistory
  let hComponentType := congrArg InterfaceBaseComponentCarrierOfHistory hHistory
  have hComponent :
      cast hComponentType Y.component = (G i.1).component := by
    apply SimpleGraph.ConnectedComponent.supp_injective
    ext d
    constructor
    · intro _
      exact (G i.1).everyMemberBelongs d
    · intro _
      let dY := Equiv.cast hObjectType.symm d
      have hdY : dY ∈ Y.component.supp := Y.everyMemberBelongs dY
      have hdCast := (interfaceBaseComponent_cast_mem hHistory Y.component dY).mp hdY
      have hRound : Equiv.cast hObjectType dY = d :=
        (Equiv.cast hObjectType).apply_symm_apply d
      simpa [dY, hRound] using hdCast
  have hComponentHEq : HEq Y.component (G i.1).component :=
    (cast_heq hComponentType Y.component).symm.trans (heq_of_eq hComponent)
  exact interfaceProposedGroupHistory_ext hHistory hComponentHEq

/-- Recombining the isolated components of a history recovers exactly the original compatible
collection. This is the insertion/deletion round trip for the collection carrier
(the proof of Lemma 3.24 [`lem:interface-components`]). -/
theorem interfaceBudgetDecomposeCompose_collection
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    interfaceBudgetDecomposeCollection W (interfaceBudgetComposeHistory W S)
      (interfaceBudgetComposeHistory_footprintsIn W S) = S := by
  classical
  let I := S.1
  let G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ →
      @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ := fun G => G
  let hgroups := interfaceBudgetCollection_projectedDisjoint_lifted W S
  let eGroups := interfaceBudgetInsertedBaseComponentsEquiv I G hgroups
  let L := interfaceProposedLowerInsertedHistory I G hgroups
  let hLocal := interfaceProposedInsertedLower_localAgreement I G hgroups
  let H := interfaceProposedCompleteHistory_of_localAgreement I G hgroups L hLocal
  let V := interfaceProposedRebasedVerticalFamily_of_localAgreement I G L hLocal
  have hLowerEq : H.lower = L := rfl
  have hVerticalEq : HEq H.verticalDefects V := HEq.rfl
  let eGraph := interfaceBudgetBaseOverlapGraphIsoOfData hLowerEq hVerticalEq
  apply Subtype.ext
  change interfaceBudgetDecomposeGroups H = S.1
  ext g
  constructor
  · intro hg
    rcases Finset.mem_image.mp hg with ⟨C, -, hIso⟩
    obtain ⟨i, hi⟩ := eGroups.surjective (eGraph.connectedComponentEquiv C)
    have hC : C = eGraph.connectedComponentEquiv.symm (eGroups i) := by
      apply eGraph.connectedComponentEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact hi.symm
    have hGraphComp : eGraph.connectedComponentEquiv.symm (eGroups i) = eGroups i := by
      cases hLowerEq
      cases hVerticalEq
      rfl
    have hGroupEq : interfaceBudgetIsolatedGroup H (eGroups i) = G i.1 := by
      exact interfaceBudgetInsertedGroup_eq I G hgroups i
    have hEq : g = G i.1 := by
      calc
        g = interfaceBudgetIsolatedGroup H C := hIso.symm
        _ = interfaceBudgetIsolatedGroup H (eGraph.connectedComponentEquiv.symm (eGroups i)) :=
          congrArg (interfaceBudgetIsolatedGroup H) hC
        _ = interfaceBudgetIsolatedGroup H (eGroups i) :=
          congrArg (interfaceBudgetIsolatedGroup H) hGraphComp
        _ = G i.1 := hGroupEq
    rw [hEq]
    exact i.2
  · intro hg
    let i : {G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ // G ∈ I} := ⟨g, hg⟩
    let C := eGraph.connectedComponentEquiv.symm (eGroups i)
    have hGraphComp : C = eGroups i := by
      dsimp [C]
      cases hLowerEq
      cases hVerticalEq
      rfl
    have hGroupEq : interfaceBudgetIsolatedGroup H (eGroups i) = g := by
      exact interfaceBudgetInsertedGroup_eq I G hgroups i
    have hGroupEqC : interfaceBudgetIsolatedGroup H C = g := by
      simpa [C, hGraphComp] using hGroupEq
    apply Finset.mem_image.mpr
    refine ⟨C, ?_, hGroupEqC⟩
    have hiSet : C ∈ (interfaceBudgetBaseComponents H : Set _) := by
      simp [interfaceBudgetBaseComponents]
    exact Finset.mem_coe.mp hiSet

/-- The explicit energy-preserving equivalence between compatible component collections and
complete histories whose assigned footprints lie in `W`. -/
noncomputable def interfaceBudgetCompatibleCollectionHistoryEquiv
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W ≃
      @InterfaceCompleteHistoriesIn n Θ₁ Θ₂ φ hφ W where
  toFun S := ⟨interfaceBudgetComposeHistory W S,
    interfaceBudgetComposeHistory_footprintsIn W S⟩
  invFun X := interfaceBudgetDecomposeCollection W X.1 X.2
  left_inv S := by
    apply Subtype.ext
    exact congrArg Subtype.val (interfaceBudgetDecomposeCompose_collection W S)
  right_inv X := by
    apply Subtype.ext
    exact interfaceBudgetComposeDecompose_history W X.1 X.2

/-- The history/collection equivalence preserves the complete excess as the sum of the component
energies used in the positive collection weight. -/
theorem interfaceBudgetCompatibleCollectionHistoryEquiv_energy
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W) :
    (interfaceBudgetCompatibleCollectionHistoryEquiv W S).1.excess =
      ∑ G ∈ S.1, interfaceProposedGroupEnergy G := by
  exact interfaceBudgetComposeHistory_energy W S

/-!
## Collection/history Equiv

```lean
noncomputable def interfaceBudgetCompatibleCollectionHistoryEquiv
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    @InterfaceCompatibleComponentCollection n Θ₁ Θ₂ φ hφ W ≃
      @InterfaceCompleteHistoriesIn n Θ₁ Θ₂ φ hφ W
```

* `W` is the finite reference patch.
* The domain is the compatible family of base components with projected footprints in `W`.
* The codomain is the carrier of complete histories whose assigned component footprints lie in `W`.
* The forward map independently inserts the family; its footprint condition is
  `interfaceBudgetComposeHistory_footprintsIn`.
* The inverse decomposes the base overlap graph into its connected components.
* `interfaceBudgetDecomposeCompose_collection` proves the collection round trip using the
  inserted base-component Equiv and the deletion identity.
* `interfaceBudgetComposeDecompose_history` proves the history round trip.
* `interfaceBudgetCompatibleCollectionHistoryEquiv_energy` states the exact energy identity used
  by the collection weight.

-/

end
end TiltedIsing.Impl.Interface

end
