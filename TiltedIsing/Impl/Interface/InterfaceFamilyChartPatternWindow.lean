-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartBallGeometry
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartObservedGroups
public import TiltedIsing.Impl.Interface.InterfacePlanarSwapEquiv

/-! # The retained window on the common planar pattern carrier

Every retained history is automatically a history on the lifted reference
faces. This allows use of the common-pattern swap equivalence in the
actual window kernel (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The physical window carrier, lifted on its box chart, lands in the
planar pattern carrier with no extra cut on the assigned footprints. -/
theorem interfacePlanarWindowClass_footprints_of_box
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (L U : Fin 3 → ℤ) (w : ℝ) (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w)
    (hn : w + 14 < c * (n : ℝ))
    (enlarge : Finset (@InterfaceProposedGroupHistory n a b φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    (F : Set OrientedReferenceFace)
    (hbox : ∀ q ∈ F, q.1.1 ∈ planarHistory_cubeBox L U)
    (hW : (W : Set _) ⊆ quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F) :
    let ch := interfaceBoxChart n a b c hc hc1 ha hb L U w hw hn
    ∀ H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ),
    H ∈ InterfacePlanarWindowClass ch enlarge W →
      (∀ d, H.lower.assignedFootprint d ⊆ F) ∧
      (∀ d : ↥H.vertical, H.assignedFootprint (.inr d) ⊆ F) := by
  intro ch H hH
  obtain ⟨hcH, S, hS⟩ := hH
  let X := interfaceCopyHistory ch H hcH.1 hcH.2
  have hS' : (interfaceBudgetCompatibleCollectionHistoryEquiv W S.1).1 = X := hS
  have hX : X.FootprintsIn (W : Set _) := by
    rw [← hS']
    exact (interfaceBudgetCompatibleCollectionHistoryEquiv W S.1).2
  have hloc : InterfaceHistoryLocalized X ch := interfaceCopyHistory_localized ch H hcH.1 hcH.2
  refine ⟨interfaceCopyHistory_lower_assigned_subset_of_window hφ c hc hc1 ha hb L U w hw hn
    W F hbox hW H hcH hX, ?_⟩
  have hlift := interfacePlanarHistoryLift_vertical_assigned_subset_of_window X ch hloc W hX
    F (fun _ hq => ch.squares 2 (planarHistory_cubeBox_subset_expanded L U (hbox _ hq))) hW
    (fun _ h => h)
  have he : interfacePlanarHistoryLift X ch hloc = H :=
    interfacePlanarHistoryLift_interfaceCopyHistory ch H hcH.1 hcH.2
  exact he ▸ hlift

/-- Reindex an existing anchored lift by the retained common-pattern
histories. The reindexing leaves every planar history and its weight intact. -/
theorem interfaceWindowPatternEquiv_of_box
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
    (L U : Fin 3 → ℤ) (w : ℝ) (hw : ∀ j, ((U j - L j : ℤ) : ℝ) ≤ w)
    (hn : w + 14 < c * (n : ℝ))
    (enlarge : Finset (@InterfaceProposedGroupHistory n a b φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n a b)))
    (F : Set OrientedReferenceFace)
    (hbox : ∀ q ∈ F, q.1.1 ∈ planarHistory_cubeBox L U)
    (hW : (W : Set _) ⊆ quotientOrientedFace (tiltedTorusQuotientCarrier n a b) '' F) :
    let ch := interfaceBoxChart n a b c hc hc1 ha hb L U w hw hn
    ∀ (e : InterfacePerturbedWindowHistories enlarge W ≃ {H // H ∈ InterfacePlanarWindowClass ch enlarge W}),
    ∃ E : InterfacePerturbedWindowHistories enlarge W ≃
      {H : InterfacePlanarPatternHistory (planarHistory_reference φ hφ) F //
        H.1 ∈ InterfacePlanarWindowClass ch enlarge W}, ∀ S, (E S).1.1 = (e S).1 := by
  intro ch e
  have hF := interfacePlanarWindowClass_footprints_of_box c hc hc1 ha hb L U w hw hn enlarge W F hbox hW
  let g : {H // H ∈ InterfacePlanarWindowClass ch enlarge W} ≃
      {H : InterfacePlanarPatternHistory (planarHistory_reference φ hφ) F //
        H.1 ∈ InterfacePlanarWindowClass ch enlarge W} :=
    { toFun := fun H => ⟨⟨H.1, hF H.1 H.2⟩, H.2⟩
      invFun := fun H => ⟨H.1.1, H.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e.trans g, fun _ => rfl⟩

end
end TiltedIsing.Impl.Interface
