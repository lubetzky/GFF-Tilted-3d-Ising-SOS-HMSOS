-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePeriodicHistoryReanchor
import TiltedIsing.Impl.Interface.InterfacePerturbedFootprintGraph
public import TiltedIsing.Impl.Interface.InterfaceGroupCubeLocality
import TiltedIsing.Impl.Interface.InterfacePositiveBudgetEquiv
import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedRegrouped

/-! # Independent deletion commutes with diagonal reanchoring -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

private theorem rebaseAxisDefectPatch_diagonalTranslate
    {n a b : ℕ+} {i : Fin 3} {τ : Cube → Bool} (K : ℤ)
    (D : Finset (AxisTorusDefect n a b i τ)) (hD : AxisDefectFamilySeparated D)
    (ρ : Cube → Bool) :
    rebaseAxisDefectPatch (sosMixedTranslateAxisDefectFamily K D)
      (sosMixedTranslateAxisDefectFamily_separated K D hD) (sosMixedLiftTranslateConfiguration K ρ) =
    sosMixedLiftTranslateConfiguration K (rebaseAxisDefectPatch D hD ρ) := by
  funext c
  let v := sosMixedLiftTranslation K
  have hc : c - v + v = c := sub_add_cancel c v
  have hp := axisPlanePoint_add_diagonal i K (c - v)
  rw [hc] at hp
  have h :
      (∃ d ∈ sosMixedTranslateAxisDefectFamily K D, axisPlanePoint i c ∈ axisSupportLift i d.support) ↔
      ∃ d ∈ D, axisPlanePoint i (c - v) ∈ axisSupportLift i d.support := by
    have hs (d : AxisTorusDefect n a b i τ) :
        axisPlanePoint i c ∈ axisSupportLift i (sosMixedTranslateAxisDefectEmbedding K d).support ↔
        axisPlanePoint i (c - v) ∈ axisSupportLift i d.support := by
      change _ ∈ axisSupportLift i (sosMixedAxisSupportTranslate i K d.support) ↔ _
      rw [axisSupportLift_translate, hp]
      constructor
      · rintro ⟨p, hP, he⟩
        exact (add_right_cancel he) ▸ hP
      · intro hP
        exact ⟨_, hP, rfl⟩
    constructor
    · rintro ⟨d, hd, hh⟩
      obtain ⟨p, hpD, rfl⟩ := Finset.mem_map.mp hd
      exact ⟨p, hpD, (hs p).mp hh⟩
    · rintro ⟨p, hpD, hh⟩
      exact ⟨_, Finset.mem_map.mpr ⟨p, hpD, rfl⟩, (hs p).mpr hh⟩
  simp only [sosMixedLiftTranslateConfiguration_apply, rebaseAxisDefectPatch, h]
  have he := congrFun (sosMixedTranslateCombineAxisDefectFamily K D hD) c
  rw [sosMixedLiftTranslateConfiguration_apply] at he
  rw [← he]

private theorem rebaseAxisDefectPatch_congr_family
    {n a b : ℕ+} {i : Fin 3} {τ : Cube → Bool}
    {D E : Finset (AxisTorusDefect n a b i τ)} (h : D = E)
    (hD : AxisDefectFamilySeparated D) (hE : AxisDefectFamilySeparated E) (ρ : Cube → Bool) :
    rebaseAxisDefectPatch D hD ρ = rebaseAxisDefectPatch E hE ρ := by
  subst E
  rfl

variable {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}

private theorem reanchor_component_mk
    (X : CompleteInterfaceHistory n a b φ hφ) (K : ℤ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (x : InterfaceBaseObject X.lower X.verticalDefects) :
    (interfaceBaseOverlapGraph (X.diagonalTranslate K).lower (X.diagonalTranslate K).verticalDefects).connectedComponentMk (X.diagonalTranslateBase K x) =
        (X.diagonalTranslateGraph K).connectedComponentEquiv C ↔
    (interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk x = C := by
  let e := X.diagonalTranslateGraph K
  change (interfaceBaseOverlapGraph (X.diagonalTranslate K).lower (X.diagonalTranslate K).verticalDefects).connectedComponentMk (e x) = e.connectedComponentEquiv C ↔ _
  rw [← iso_connectedComponentEquiv_mk e x]
  exact (X.diagonalTranslateGraph K).connectedComponentEquiv.injective.eq_iff

/-- Restricting the actual three-stage spin configuration to one component
commutes with reanchoring the complete history and the selected component. -/
theorem interfaceRestrictedInterface_diagonalTranslate
    (X : CompleteInterfaceHistory n a b φ hφ) (K : ℤ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    interfaceRestrictedInterface (X.diagonalTranslate K)
        (fun D => D = (X.diagonalTranslateGraph K).connectedComponentEquiv C) =
      sosMixedLiftTranslateConfiguration K (interfaceRestrictedInterface X (fun D => D = C)) := by
  let Y := X.diagonalTranslate K
  let C' := (X.diagonalTranslateGraph K).connectedComponentEquiv C
  have hO : interfaceRetainedOuterDefects Y.lower Y.verticalDefects (· = C') =
      sosMixedTranslateAxisDefectFamily K
        (interfaceRetainedOuterDefects X.lower X.verticalDefects (· = C)) := by
    ext x
    simp only [interfaceRetainedOuterDefects, sosMixedTranslateAxisDefectFamily, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxC⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨_, hC⟩ := hxC
      exact Finset.mem_map.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hd, (reanchor_component_mk X K C (interfaceLowerBaseObject X.lower X.verticalDefects (.inl ⟨d, hd⟩))).mp hC⟩, rfl⟩
    · intro hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hd, _, hC⟩ := Finset.mem_filter.mp hd
      have hd' : sosMixedTranslateAxisDefectEmbedding K d ∈ Y.lower.outerDefects :=
        Finset.mem_map.mpr ⟨d, hd, rfl⟩
      exact ⟨hd', hd', (reanchor_component_mk X K C (interfaceLowerBaseObject X.lower X.verticalDefects (.inl ⟨d, hd⟩))).mpr hC⟩
  have hI : interfaceRetainedInnerDefects Y.lower Y.verticalDefects (· = C') =
      sosMixedTranslateAxisDefectFamily K
        (interfaceRetainedInnerDefects X.lower X.verticalDefects (· = C)) := by
    ext x
    simp only [interfaceRetainedInnerDefects, sosMixedTranslateAxisDefectFamily, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxC⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨_, hC⟩ := hxC
      exact Finset.mem_map.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hd, (reanchor_component_mk X K C (interfaceLowerBaseObject X.lower X.verticalDefects (.inr ⟨d, hd⟩))).mp hC⟩, rfl⟩
    · intro hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hd, _, hC⟩ := Finset.mem_filter.mp hd
      have hd' : sosMixedTranslateAxisDefectEmbedding K d ∈ Y.lower.innerDefects :=
        Finset.mem_map.mpr ⟨d, hd, rfl⟩
      exact ⟨hd', hd', (reanchor_component_mk X K C (interfaceLowerBaseObject X.lower X.verticalDefects (.inr ⟨d, hd⟩))).mpr hC⟩
  have hV : interfaceRetainedVerticalDefects Y (· = C') =
      sosMixedTranslateAxisDefectFamily K (interfaceRetainedVerticalDefects X (· = C)) := by
    ext x
    simp only [interfaceRetainedVerticalDefects, sosMixedTranslateAxisDefectFamily, Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxC⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨_, hC⟩ := hxC
      exact Finset.mem_map.mpr ⟨d, Finset.mem_filter.mpr ⟨hd, hd, (reanchor_component_mk X K C (.inr ⟨d, hd⟩)).mp hC⟩, rfl⟩
    · intro hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hd, _, hC⟩ := Finset.mem_filter.mp hd
      have hd' : sosMixedTranslateAxisDefectEmbedding K d ∈ Y.verticalDefects :=
        Finset.mem_map.mpr ⟨d, hd, rfl⟩
      exact ⟨hd', hd', (reanchor_component_mk X K C (.inr ⟨d, hd⟩)).mpr hC⟩
  have hi : interfaceRestrictedIntermediate Y.lower Y.verticalDefects (· = C') =
      sosMixedLiftTranslateConfiguration K
        (interfaceRestrictedIntermediate X.lower X.verticalDefects (· = C)) := by
    unfold interfaceRestrictedIntermediate
    refine (sosPositiveLocality_combineAxisDefectFamily_eq_of_familyEq _ _ _
      (hO ▸ interfaceRetainedOuterDefects_separated Y.lower Y.verticalDefects (· = C')) hO).trans ?_
    exact (sosMixedTranslateCombineAxisDefectFamily K _ _).symm
  have ho : interfaceRestrictedOutput Y.lower Y.verticalDefects (· = C') =
      sosMixedLiftTranslateConfiguration K
        (interfaceRestrictedOutput X.lower X.verticalDefects (· = C)) := by
    unfold interfaceRestrictedOutput
    rw [hi]
    exact (rebaseAxisDefectPatch_congr_family hI _
      (hI ▸ interfaceRetainedInnerDefects_separated Y.lower Y.verticalDefects (· = C')) _).trans
      (rebaseAxisDefectPatch_diagonalTranslate K _ _ _)
  change interfaceRestrictedInterface Y (· = C') = _
  unfold interfaceRestrictedInterface
  rw [ho]
  exact (rebaseAxisDefectPatch_congr_family hV _
    (hV ▸ interfaceRetainedVerticalDefects_separated Y (· = C')) _).trans
    (rebaseAxisDefectPatch_diagonalTranslate K _ _ _)

private theorem reanchor_isolated_interface
    (X : CompleteInterfaceHistory n a b φ hφ)
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
    (interfaceBudgetIsolatedGroup X C).history.interface =
      interfaceRestrictedInterface X (· = C) :=
  (Classical.choose_spec (interfaceComponents_independentDeletion_innerData X (· = C))).2.2.2.2.2.1

private theorem reanchor_atom_eq_of_history_eq
    (z w : @InterfaceProposedGroupHistory n a b φ hφ) (h : z.history = w.history) : z = w := by
  rcases z with ⟨X, C, hC⟩
  rcases w with ⟨Y, D, hD⟩
  dsimp only at h
  subst Y
  obtain ⟨d, hd⟩ := C.exists_rep
  have he := hd.symm.trans (hD d)
  subst D
  rfl

/-- Canonical decomposition into isolated atoms commutes with the actual
diagonal translation of the complete periodic history. -/
theorem interfaceHistoryAtoms_diagonalTranslate
    (X : CompleteInterfaceHistory n a b φ hφ) (K : ℤ) :
    interfaceHistoryAtoms (X.diagonalTranslate K) =
      (interfaceHistoryAtoms X).image (fun z => z.diagonalTranslate K) := by
  let e := (X.diagonalTranslateGraph K).connectedComponentEquiv
  have h (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent) :
      interfaceBudgetIsolatedGroup (X.diagonalTranslate K) (e C) =
        (interfaceBudgetIsolatedGroup X C).diagonalTranslate K := by
    apply reanchor_atom_eq_of_history_eq
    apply CompleteInterfaceHistory.eq_of_interface
    change (interfaceBudgetIsolatedGroup (X.diagonalTranslate K) (e C)).history.interface =
      sosMixedLiftTranslateConfiguration K (interfaceBudgetIsolatedGroup X C).history.interface
    rw [reanchor_isolated_interface, reanchor_isolated_interface]
    exact interfaceRestrictedInterface_diagonalTranslate X K C
  change (interfaceBudgetBaseComponents (X.diagonalTranslate K)).image
      (interfaceBudgetIsolatedGroup (X.diagonalTranslate K)) =
    ((interfaceBudgetBaseComponents X).image (interfaceBudgetIsolatedGroup X)).image _
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨D, _, rfl⟩
    obtain ⟨C, rfl⟩ := e.surjective D
    exact ⟨_, ⟨C, mem_interfaceBudgetBaseComponents X C, rfl⟩, (h C).symm⟩
  · rintro ⟨_, ⟨C, _, rfl⟩, rfl⟩
    exact ⟨e C, mem_interfaceBudgetBaseComponents (X.diagonalTranslate K) (e C), h C⟩

end
end TiltedIsing.Impl.Interface
