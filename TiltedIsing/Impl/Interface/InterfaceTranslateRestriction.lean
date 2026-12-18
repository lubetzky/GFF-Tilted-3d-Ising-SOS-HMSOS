-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateBase
public import TiltedIsing.Impl.Interface.ExpandedFootprint
public import TiltedIsing.Impl.Interface.InterfaceTranslatePatch

/-! # Translation of whole-component selection -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
  (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
  (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ0)

/-- Translation carries the component of a base object to the component of its image. -/
theorem interfaceTranslate_componentMk (d : InterfaceBaseObject X.lower X.verticalDefects) :
    (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv
      ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d) =
    (interfaceBaseOverlapGraph (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects).connectedComponentMk
      (interfaceBaseObjectTr u hφ X d) := rfl

/-- Translation sends the lower base object of a defect to that of its translate. -/
theorem interfaceTranslate_lowerBaseObject (d : HistoryDefect X.lower) :
    interfaceBaseObjectTr (hφ0' := hφ0') u hφ X
      (interfaceLowerBaseObject X.lower X.verticalDefects d) =
    interfaceLowerBaseObject (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects
      (historyDefectTr u hφ X.lower d) := rfl

/-- Selection of a lower defect by a singleton base component is translation invariant. -/
theorem interfaceTranslate_lowerSelection
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (d : HistoryDefect X.lower) :
    (interfaceBaseOverlapGraph (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
        (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects
        (historyDefectTr u hφ X.lower d)) =
      (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C ↔
    (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk
      (interfaceLowerBaseObject X.lower X.verticalDefects d) = C := by
  rw [← interfaceTranslate_lowerBaseObject, ← interfaceTranslate_componentMk]
  exact (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv.injective.eq_iff

/-- The selected outer family commutes with translation. -/
theorem interfaceTranslate_retainedOuter
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceRetainedOuterDefects (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects
      (fun D => D = (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C) =
    interfaceTranslateDefectFamily u hφ
      (interfaceRetainedOuterDefects X.lower X.verticalDefects (fun D => D = C)) := by
  ext a'
  constructor
  · intro ha'
    obtain ⟨ha', hsel⟩ := Finset.mem_filter.mp ha'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨_, hsel⟩ := hsel
    apply Finset.mem_image.mpr
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, ha, ?_⟩, rfl⟩
    exact (interfaceTranslate_lowerSelection u hφ X C (Sum.inl ⟨a, ha⟩)).mp hsel
  · intro ha'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨ha, _, hsel⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha, ?_⟩
    exact (interfaceTranslate_lowerSelection u hφ X C (Sum.inl ⟨a, ha⟩)).mpr hsel

/-- The selected inner family commutes with translation. -/
theorem interfaceTranslate_retainedInner
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceRetainedInnerDefects (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects
      (fun D => D = (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C) =
    interfaceTranslateDefectFamily u rfl
      (interfaceRetainedInnerDefects X.lower X.verticalDefects (fun D => D = C)) := by
  ext a'
  constructor
  · intro ha'
    obtain ⟨ha', hsel⟩ := Finset.mem_filter.mp ha'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨_, hsel⟩ := hsel
    apply Finset.mem_image.mpr
    refine ⟨a, Finset.mem_filter.mpr ⟨ha, ha, ?_⟩, rfl⟩
    exact (interfaceTranslate_lowerSelection u hφ X C (Sum.inr ⟨a, ha⟩)).mp hsel
  · intro ha'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨ha, _, hsel⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ ha, ?_⟩
    exact (interfaceTranslate_lowerSelection u hφ X C (Sum.inr ⟨a, ha⟩)).mpr hsel

/-- A vertical defect is retained for a translated singleton component exactly when its
original is retained for the original component. -/
theorem interfaceTranslate_retainedVertical_mem
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (d : ↥X.verticalDefects) :
    (interfaceVerticalTr (hφ0' := hφ0') u hφ X d).1 ∈
      interfaceRetainedVerticalDefects (interfaceTranslateHistory (hφ0' := hφ0') u hφ X)
        (fun D => D = (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C) ↔
    d.1 ∈ interfaceRetainedVerticalDefects X (fun D => D = C) := by
  simp only [interfaceRetainedVerticalDefects, Finset.mem_filter]
  constructor
  · rintro ⟨_, hd, heq⟩
    refine ⟨d.2, d.2, ?_⟩
    apply (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv.injective
    rw [interfaceTranslate_componentMk]
    exact heq
  · rintro ⟨_, hd, heq⟩
    refine ⟨(interfaceVerticalTr (hφ0' := hφ0') u hφ X d).2,
      (interfaceVerticalTr (hφ0' := hφ0') u hφ X d).2, ?_⟩
    have ht := congrArg (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv heq
    rw [interfaceTranslate_componentMk] at ht
    exact ht

/-- The retained vertical family is the translated original family. -/
theorem interfaceTranslate_retainedVertical
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceRetainedVerticalDefects (interfaceTranslateHistory (hφ0' := hφ0') u hφ X)
        (fun D => D = (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C) =
      interfaceTranslateDefectFamily u rfl (interfaceRetainedVerticalDefects X (fun D => D = C)) := by
  ext d'
  constructor
  · intro hd'
    have hm : d' ∈ (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects :=
      (Finset.mem_filter.mp hd').1
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
    apply Finset.mem_image.mpr
    refine ⟨d, ?_, rfl⟩
    exact (interfaceTranslate_retainedVertical_mem u hφ X C ⟨d, hd⟩).mp hd'
  · intro hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
    have hm : d ∈ X.verticalDefects := (Finset.mem_filter.mp hd).1
    exact (interfaceTranslate_retainedVertical_mem u hφ X C ⟨d, hm⟩).mpr hd

private theorem combine_family_congr {i : Fin 3} {τ : Cube → Bool}
    (F G : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : AxisDefectFamilySeparated F) (hG : AxisDefectFamilySeparated G) (h : F = G) :
    combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF =
      combineAxisDefectFamily n Θ₁ Θ₂ i τ G hG := by
  cases h
  rfl

private theorem rebase_family_congr {i : Fin 3} {τ : Cube → Bool}
    (F G : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : AxisDefectFamilySeparated F) (hG : AxisDefectFamilySeparated G) (h : F = G)
    (a b : Cube → Bool) (hab : a = b) :
    rebaseAxisDefectPatch F hF a = rebaseAxisDefectPatch G hG b := by
  cases h
  cases hab
  rfl

/-- The restricted intermediate surface commutes with translation. -/
theorem interfaceTranslate_restrictedIntermediate
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceRestrictedIntermediate (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects
      (fun D => D = (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C) =
    physicalInterfaceCubeTranslate u
      (interfaceRestrictedIntermediate X.lower X.verticalDefects (fun D => D = C)) := by
  unfold interfaceRestrictedIntermediate
  trans combineAxisDefectFamily n Θ₁ Θ₂ 0 φ'.1
      (interfaceTranslateDefectFamily u hφ (interfaceRetainedOuterDefects X.lower X.verticalDefects (fun D => D = C)))
      (interfaceTranslateDefectFamily_separated u hφ _ (interfaceRetainedOuterDefects_separated _ _ _))
  · exact combine_family_congr _ _ _ _ (interfaceTranslate_retainedOuter u hφ X C)
  · exact combineAxisDefectFamily_interfaceTranslate u hφ _ _

/-- The restricted lower output commutes with translation. -/
theorem interfaceTranslate_restrictedOutput
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceRestrictedOutput (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects
      (fun D => D = (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C) =
    physicalInterfaceCubeTranslate u
      (interfaceRestrictedOutput X.lower X.verticalDefects (fun D => D = C)) := by
  unfold interfaceRestrictedOutput
  trans rebaseAxisDefectPatch (interfaceTranslateDefectFamily u rfl
      (interfaceRetainedInnerDefects X.lower X.verticalDefects (fun D => D = C)))
      (interfaceTranslateDefectFamily_separated u rfl _ (interfaceRetainedInnerDefects_separated _ _ _))
      (physicalInterfaceCubeTranslate u (interfaceRestrictedIntermediate X.lower X.verticalDefects (fun D => D = C)))
  · exact rebase_family_congr _ _ _ _ (interfaceTranslate_retainedInner u hφ X C) _ _
      (interfaceTranslate_restrictedIntermediate u hφ X C)
  · exact rebaseAxisDefectPatch_translate u rfl _ _ _

/-- The restricted third-stage interface commutes with translation. -/
theorem interfaceTranslate_restrictedInterface
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceRestrictedInterface (interfaceTranslateHistory (hφ0' := hφ0') u hφ X)
      (fun D => D = (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C) =
    physicalInterfaceCubeTranslate u (interfaceRestrictedInterface X (fun D => D = C)) := by
  unfold interfaceRestrictedInterface
  trans rebaseAxisDefectPatch (interfaceTranslateDefectFamily u rfl
      (interfaceRetainedVerticalDefects X (fun D => D = C)))
      (interfaceTranslateDefectFamily_separated u rfl _ (interfaceRetainedVerticalDefects_separated _ _))
      (physicalInterfaceCubeTranslate u (interfaceRestrictedOutput X.lower X.verticalDefects (fun D => D = C)))
  · exact rebase_family_congr _ _ _ _ (interfaceTranslate_retainedVertical u hφ X C) _ _
      (interfaceTranslate_restrictedOutput u hφ X C)
  · exact rebaseAxisDefectPatch_translate u rfl _ _ _

end
end TiltedIsing.Impl.Interface
