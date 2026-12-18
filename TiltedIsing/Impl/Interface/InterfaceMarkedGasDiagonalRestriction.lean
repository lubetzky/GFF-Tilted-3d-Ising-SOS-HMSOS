-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasDiagonalHistory

/-! # Restrictions of actual diagonal histories -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical
noncomputable section

/-- A proposed group contains every base object, so its restricted outer family is the full family. -/
theorem interfaceMarkedGas_retainedOuter_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRetainedOuterDefects a.history.lower a.history.verticalDefects (fun D => D = a.component) =
      a.history.lower.outerDefects := by
  ext d
  simp only [interfaceRetainedOuterDefects, Finset.mem_filter]
  constructor
  · exact And.left
  · intro hd
    refine ⟨hd, hd, ?_⟩
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp
      (a.everyMemberBelongs (interfaceLowerBaseObject _ _ (Sum.inl ⟨d, hd⟩)))

/-- The restricted inner family of a proposed group is the full inner family. -/
theorem interfaceMarkedGas_retainedInner_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRetainedInnerDefects a.history.lower a.history.verticalDefects (fun D => D = a.component) =
      a.history.lower.innerDefects := by
  ext d
  simp only [interfaceRetainedInnerDefects, Finset.mem_filter]
  constructor
  · exact And.left
  · intro hd
    refine ⟨hd, hd, ?_⟩
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp
      (a.everyMemberBelongs (interfaceLowerBaseObject _ _ (Sum.inr ⟨d, hd⟩)))

/-- The restricted vertical family of a proposed group is the full vertical family. -/
theorem interfaceMarkedGas_retainedVertical_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRetainedVerticalDefects a.history (fun D => D = a.component) =
      a.history.verticalDefects := by
  ext d
  simp only [interfaceRetainedVerticalDefects, Finset.mem_filter]
  constructor
  · exact And.left
  · intro hd
    refine ⟨hd, hd, ?_⟩
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp
      (a.everyMemberBelongs (Sum.inr ⟨d, hd⟩))

private theorem combine_family_eq {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ : Cube → Bool}
    (F G : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : AxisDefectFamilySeparated F) (hG : AxisDefectFamilySeparated G) (h : F = G) :
    combineAxisDefectFamily n Θ₁ Θ₂ i τ F hF = combineAxisDefectFamily n Θ₁ Θ₂ i τ G hG := by
  cases h
  rfl

/-- Isolating a proposed group leaves its three reconstructed configurations unchanged. -/
theorem interfaceMarkedGas_restrictedConfigurations
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (a : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) :
    interfaceRestrictedIntermediate a.history.lower a.history.verticalDefects (fun D => D = a.component) =
        a.history.lower.intermediate ∧
    interfaceRestrictedOutput a.history.lower a.history.verticalDefects (fun D => D = a.component) =
        a.history.lower.finalSurface ∧
    interfaceRestrictedInterface a.history (fun D => D = a.component) = a.history.interface := by
  have hH : interfaceRestrictedIntermediate a.history.lower a.history.verticalDefects
      (fun D => D = a.component) = a.history.lower.intermediate := by
    unfold interfaceRestrictedIntermediate
    exact (combine_family_eq _ _ _ _ (interfaceMarkedGas_retainedOuter_eq a)).trans
      a.history.lower.intermediateIsPatch.symm
  have hS : interfaceRestrictedOutput a.history.lower a.history.verticalDefects
      (fun D => D = a.component) = a.history.lower.finalSurface := by
    unfold interfaceRestrictedOutput
    rw [hH]
    funext c
    rw [rebaseAxisDefectPatch_eq_of_reference_eq _ _ _ c rfl]
    exact congrFun ((combine_family_eq _ _ _ _ (interfaceMarkedGas_retainedInner_eq a)).trans
      a.history.lower.finalIsPatch.symm) c
  refine ⟨hH, hS, ?_⟩
  unfold interfaceRestrictedInterface
  rw [hS]
  funext c
  rw [rebaseAxisDefectPatch_eq_of_reference_eq _ _ _ c rfl]
  exact congrFun ((combine_family_eq _ _ _ _ (interfaceMarkedGas_retainedVertical_eq a)).trans
    a.history.interfaceIsPatch.symm) c

/-- Each restricted configuration of the actual translated atom is the
    diagonal translate of the corresponding original restricted configuration. -/
theorem interfaceMarkedGas_actualDiagonal_restrictedConfigurations
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    let b := interfaceMarkedGas_actualDiagonalAtom M a K
    interfaceRestrictedIntermediate b.history.lower b.history.verticalDefects (fun D => D = b.component) =
      sosMixedLiftTranslateConfiguration K
        (interfaceRestrictedIntermediate a.history.lower a.history.verticalDefects (fun D => D = a.component)) ∧
    interfaceRestrictedOutput b.history.lower b.history.verticalDefects (fun D => D = b.component) =
      sosMixedLiftTranslateConfiguration K
        (interfaceRestrictedOutput a.history.lower a.history.verticalDefects (fun D => D = a.component)) ∧
    interfaceRestrictedInterface b.history (fun D => D = b.component) =
      sosMixedLiftTranslateConfiguration K
        (interfaceRestrictedInterface a.history (fun D => D = a.component)) := by
  dsimp only
  obtain ⟨hH, hS, hI⟩ := interfaceMarkedGas_restrictedConfigurations a
  obtain ⟨hH', hS', hI'⟩ := interfaceMarkedGas_restrictedConfigurations
    (interfaceMarkedGas_actualDiagonalAtom M a K)
  rw [hH', hS', hI', hH, hS, hI]
  exact ⟨rfl, rfl, rfl⟩

/-- The translated actual expanded footprint is built from the translated
base footprint and the three translated actual configurations. -/
theorem interfaceMarkedGas_actualDiagonal_expandedFootprint_data
    {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (a : InterfaceAtomOf M) (K : ℤ) :
    interfaceExpandedFootprint (interfaceMarkedGas_actualDiagonalAtom M a K).history
        (interfaceMarkedGas_actualDiagonalAtom M a K).component =
      interfaceExpandedFootprintFromData
        (sosMixedLiftTranslateReference K (interfaceReferenceSurface M)).1
        (sosMixedTranslateOrientedFace K '' interfaceProposedGroupFootprint a)
        (sosMixedLiftTranslateConfiguration K a.history.lower.intermediate)
        (sosMixedLiftTranslateConfiguration K a.history.lower.finalSurface)
        (sosMixedLiftTranslateConfiguration K a.history.interface) := by
  rw [interfaceExpandedFootprint_eq_fromData]
  change interfaceExpandedFootprintFromData _
    (interfaceProposedGroupFootprint (interfaceMarkedGas_actualDiagonalAtom M a K)) _ _ _ = _
  rw [← interfaceMarkedGas_actualDiagonalAtom_footprint]
  obtain ⟨hH, hS, hI⟩ := interfaceMarkedGas_restrictedConfigurations
    (interfaceMarkedGas_actualDiagonalAtom M a K)
  rw [hH, hS, hI]
  rfl

end
end TiltedIsing.Impl.Interface
