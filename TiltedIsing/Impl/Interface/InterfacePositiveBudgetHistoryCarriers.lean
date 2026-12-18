-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceComponentsParent
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetComponentCoefficients
public import TiltedIsing.Impl.Interface.ExpandedFootprintCoverage

/-! # Carriers for the interface component/history expansion

The component collections in §3.3.3 [`sec:interface-components`], and the actual complete
histories with assigned footprints in a finite patch. The projected footprint is used for the
finite patch, while the component energies remain the allocated three-stage energies.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The physical quotient footprint of one complete base component. -/
def interfaceBudgetComponentProjectedFootprint
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
    interfaceProposedGroupFootprint G

/-- Compatible finite collections whose projected footprints are contained in `W`. This is
the explicit carrier used in the first coordinate of `interfacePositiveBudgetComponentCoefficients`.
-/
abbrev InterfaceCompatibleComponentCollection
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :=
  {S : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) //
    (∀ G ∈ S, interfaceBudgetComponentProjectedFootprint G ⊆ (W : Set _)) ∧
    (∀ G ∈ S, ∀ H ∈ S, G ≠ H →
      Disjoint (interfaceBudgetComponentProjectedFootprint G)
        (interfaceBudgetComponentProjectedFootprint H))}

/-- Actual complete three-stage histories whose assigned base-component footprints lie in the
physical patch `W`. -/
abbrev InterfaceCompleteHistoriesIn
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :=
  {X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ //
    X.FootprintsIn (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))}

/-- The Boltzmann weight assigned to a compatible collection in `F^I_t(W)`. -/
def interfaceCompatibleComponentCollectionWeight (t : ℝ)
    (S : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-t * ∑ G ∈ S, interfaceProposedGroupEnergy G))

/-- Projected disjointness implies disjointness of the assigned common-lift footprints, so the
independent insertion theorem applies to every compatible collection. -/
theorem interfaceBudgetCollection_projectedDisjoint_lifted
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (S : InterfaceCompatibleComponentCollection W) :
    ∀ (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ), G ∈ S.1 →
      ∀ (H : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ), H ∈ S.1 → G ≠ H →
      Disjoint (interfaceProposedGroupFootprint G) (interfaceProposedGroupFootprint H) := by
  intro G hG H hH hne
  apply Set.disjoint_left.mpr
  intro q hqG hqH
  have hprojectedG :
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        interfaceBudgetComponentProjectedFootprint G := ⟨q, hqG, rfl⟩
  have hprojectedH :
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈
        interfaceBudgetComponentProjectedFootprint H := ⟨q, hqH, rfl⟩
  exact (Set.disjoint_left.mp (S.2.2 G hG H hH hne)) hprojectedG hprojectedH

/-- A proposed group contains every base object of its selected component, so its allocated
three-stage component energy is exactly the excess of its actual history. -/
theorem interfaceBudgetGroupEnergy_eq_historyExcess
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    interfaceProposedGroupEnergy G = G.history.excess := by
  let X := G.history
  let C := G.component
  let keep : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent → Prop :=
    fun D => D = C
  have hkeep : ∀ D, keep D := by
    intro D
    obtain ⟨d, hd⟩ := D.exists_rep
    have hdC : d ∈ C.supp := G.everyMemberBelongs d
    exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hd hdC
  have hrestrict : interfaceRestrictedInterface X keep = X.interface := by
    have hfun : keep = fun _ => True := funext (fun D => propext ⟨fun _ => trivial,
      fun _ => hkeep D⟩)
    rw [hfun, interfaceRestrictedInterface_all]
  have henergy := interfaceIsolatedComponent_excess X C
  rw [hrestrict] at henergy
  change (interfaceBaseFootprintComponents X.lower X.verticalDefects C).2 = X.excess
  simpa [CompleteInterfaceHistory.excess] using henergy.symm

/-- Independent insertion produces a complete history and adds the allocated component
energies as the actual complete-history excesses. -/
theorem interfaceBudgetCollection_insert
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    ∃ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      X.excess = ∑ i ∈ I, (G i).history.excess := by
  obtain ⟨X, -, -, -, -, -, -, -, henergy⟩ :=
    interfaceProposedGroups_independentInsertion I G hgroups
  exact ⟨X, henergy⟩

/-- Independent insertion adds the allocated component energies used by the collection weight.
Its lower contribution is the SOS carried-component sum and its vertical contribution is the
third-stage energy sum. -/
theorem interfaceBudgetCollection_insert_allocatedEnergy
    {ι : Type*} (I : Finset ι)
    (G : ι → @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)
    (hgroups : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (interfaceProposedGroupFootprint (G i))
        (interfaceProposedGroupFootprint (G j))) :
    ∃ X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      X.excess = ∑ i ∈ I, interfaceProposedGroupEnergy (G i) := by
  obtain ⟨X, henergy⟩ := interfaceBudgetCollection_insert I G hgroups
  refine ⟨X, ?_⟩
  rw [henergy]
  apply Finset.sum_congr rfl
  intro i hi
  exact (interfaceBudgetGroupEnergy_eq_historyExcess (G i)).symm

end
end TiltedIsing.Impl.Interface

end
