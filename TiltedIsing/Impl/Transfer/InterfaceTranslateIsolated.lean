-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateIdentify
public import TiltedIsing.Impl.Interface.InterfaceTranslateRestriction
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetEquiv

/-! # Translation of isolated component histories -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Isolating a component commutes with translation of the complete history. -/
theorem interfaceBudgetIsolatedHistory_translate
    {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ0)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceBudgetIsolatedHistory (interfaceTranslateHistory (hφ0' := hφ0') u hφ X)
      ((interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C) =
    interfaceTranslateHistory (hφ0' := hφ0') u hφ (interfaceBudgetIsolatedHistory X C) := by
  apply completeHistory_eq_of_interface
  have h₁ := Classical.choose_spec (interfaceComponents_independentDeletion_innerData
    (interfaceTranslateHistory (hφ0' := hφ0') u hφ X)
    (fun D => D = (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C))
  have h₂ := Classical.choose_spec (interfaceComponents_independentDeletion_innerData X (fun D => D = C))
  change (interfaceBudgetIsolatedHistory (interfaceTranslateHistory (hφ0' := hφ0') u hφ X)
      ((interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C)).interface =
    physicalInterfaceCubeTranslate u (interfaceBudgetIsolatedHistory X C).interface
  rw [show (interfaceBudgetIsolatedHistory (interfaceTranslateHistory (hφ0' := hφ0') u hφ X)
      ((interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C)).interface = _
      from h₁.2.2.2.2.2.1,
    show (interfaceBudgetIsolatedHistory X C).interface = _ from h₂.2.2.2.2.2.1]
  exact interfaceTranslate_restrictedInterface u hφ X C

/-- A proposed group is determined by its complete history. -/
theorem interfaceProposedGroup_eq_of_history
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1}
    (G H : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ0)
    (h : G.history = H.history) : G = H := by
  cases G with
  | mk g c hc =>
    cases H with
    | mk h d hd =>
      cases h
      haveI := (interfaceBudgetGroup_baseGraph_connected ⟨g, c, hc⟩).preconnected.subsingleton_connectedComponent
      have heq : c = d := Subsingleton.elim _ _
      cases heq
      rfl

/-- The canonical isolated atom itself commutes with translation. -/
theorem interfaceBudgetIsolatedGroup_translate
    {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ0)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceBudgetIsolatedGroup (interfaceTranslateHistory (hφ0' := hφ0') u hφ X)
      ((interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C) =
    interfaceAtomTr (hφ0' := hφ0') u hφ (interfaceBudgetIsolatedGroup X C) := by
  apply interfaceProposedGroup_eq_of_history
  exact interfaceBudgetIsolatedHistory_translate u hφ X C

/-- The decomposition into isolated atoms commutes with translation. -/
theorem interfaceBudgetDecomposeGroups_translate
    {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ0) :
    interfaceBudgetDecomposeGroups (interfaceTranslateHistory (hφ0' := hφ0') u hφ X) =
      (interfaceBudgetDecomposeGroups X).image (interfaceAtomTr (hφ0' := hφ0') u hφ) := by
  ext G
  simp only [interfaceBudgetDecomposeGroups, Finset.mem_image]
  constructor
  · rintro ⟨D, _, rfl⟩
    let C := (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv.symm D
    refine ⟨interfaceBudgetIsolatedGroup X C, ⟨C, ?_, rfl⟩, ?_⟩
    · simp [interfaceBudgetBaseComponents]
    · rw [← interfaceBudgetIsolatedGroup_translate]
      exact congrArg (interfaceBudgetIsolatedGroup _)
        ((interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv.apply_symm_apply D)
  · rintro ⟨_, ⟨C, _, rfl⟩, rfl⟩
    refine ⟨(interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C, ?_, ?_⟩
    · change _ ∈ @Finset.univ _ (Fintype.ofFinite _)
      exact @Finset.mem_univ _ (Fintype.ofFinite _) _
    · exact interfaceBudgetIsolatedGroup_translate u hφ X C

/-! ## Statement
Source: the proof of Lemma 3.24 [`lem:interface-components`], isolation of whole components and atom decomposition.
`interfaceBudgetIsolatedGroup_translate` translates the isolated atom of an arbitrary component;
`interfaceBudgetDecomposeGroups_translate` translates the complete finite decomposition. The vector
`u` is arbitrary and `hφ` identifies the translated reference. No constants or extra hypotheses. -/

end
end TiltedIsing.Impl.Transfer
