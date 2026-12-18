-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateExpanded
public import TiltedIsing.Impl.Interface.InterfaceTranslateRestriction

/-! # Translation of the expanded footprint of a history -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- The expanded footprint of an isolated base component translates with the history. -/
theorem interfaceExpandedFootprint_translate
    {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ0)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceExpandedFootprint (interfaceTranslateHistory (hφ0' := hφ0') u hφ X)
      ((interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C) =
      orientedFaceShift u '' interfaceExpandedFootprint X C := by
  have hP : (interfaceBaseFootprintComponents
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects
      ((interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C)).1 =
      orientedFaceShift u '' (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 := by
    ext q
    rw [interfaceBaseFootprintComponents_translate u hφ X C q]
    constructor
    · intro hq
      refine ⟨orientedFaceShift (-u) q, hq, ?_⟩
      simp [orientedFaceShift_neg_apply, orientedFaceShift]
    · rintro ⟨r, hr, rfl⟩
      simpa [orientedFaceShift_neg_apply, orientedFaceShift] using hr
  rw [interfaceExpandedFootprint_eq_fromData, interfaceExpandedFootprint_eq_fromData,
    hφ, hP, interfaceTranslate_restrictedIntermediate, interfaceTranslate_restrictedOutput,
    interfaceTranslate_restrictedInterface]
  exact interfaceExpandedFootprintFromData_translate u _ _ _ _ _

/-- The ordinary footprint of a deleted group is translated along with its source component. -/
theorem interfaceBudgetIsolatedGroup_footprint_translate
    {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
    (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ0)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (q : OrientedReferenceFace) :
    q ∈ interfaceProposedGroupFootprint (interfaceBudgetIsolatedGroup
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X)
      ((interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C)) ↔
    orientedFaceShift (-u) q ∈ interfaceProposedGroupFootprint (interfaceBudgetIsolatedGroup X C) := by
  rw [interfaceBudgetIsolatedGroup_footprint_eq_component,
    interfaceBudgetIsolatedGroup_footprint_eq_component]
  exact interfaceBaseFootprintComponents_translate u hφ X C q

/-! ## Statement

Source: §3.3.6 [`sec:interface-perturbed-projected-history`], expanded footprint formed from the isolated
component's reference pattern and three reconstructed configurations. The declaration
`interfaceExpandedFootprint_translate` asserts equality with its image under arbitrary cube
translation `u`, simultaneously translating the history and its selected component. The
identification `hφ` fixes the translated reference; no additional mathematical hypothesis or
constant is introduced. -/

end
end TiltedIsing.Impl.Interface
