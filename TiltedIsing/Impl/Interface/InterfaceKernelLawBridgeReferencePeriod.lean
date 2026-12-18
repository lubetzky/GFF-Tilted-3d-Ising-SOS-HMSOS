-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeCopiedShift
public import TiltedIsing.Impl.Interface.InterfaceReferenceCube
public import TiltedIsing.Impl.Interface.IsolatedPatchPeriodic

/-! # Reference-relative column records under periods

The observation records a column relative to the reference cube (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). A physical period shifts both objects together.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- A periodic vertical defect has the same transition record at reference
cubes whose diagonal sites differ by the projection of a physical period. -/
theorem interfaceGroupThirdStageColumn_referenceCube_physicalPeriod
    {n a b : ℕ+} {ψ : Cube → Bool} (d : AxisTorusDefect n a b 2 ψ)
    (φ : Cube → Bool) (x : ℤ × ℤ) (q : ℤ × ℤ)
    (hφ : ∀ c, φ (c + physicalPeriods n a b q) = φ c)
    (hne : (referenceOccupiedParams φ x).Nonempty)
    (hbdd : BddAbove (referenceOccupiedParams φ x)) :
    let t := physicalPeriods n a b q
    let c := referenceCube φ x
    let c' := referenceCube φ (x + diagProj t)
    interfaceColumnTransitionDataOf (fun k => d.configuration (c'.1, c'.2.1, k)) c'.2.2 =
      interfaceColumnTransitionDataOf (fun k => d.configuration (c.1, c.2.1, k)) c.2.2 := by
  dsimp only
  rw [referenceCube_add_period φ _ hφ x hne hbdd]
  exact interfaceGroupThirdStageColumn_physicalPeriod d
    ((referenceCube φ x).1, (referenceCube φ x).2.1) (referenceCube φ x).2.2 q

/-- A translated column has the same offset and transition record relative to
translated reference cubes. -/
theorem interfaceGroupThirdStageColumn_relative_physicalPeriod
    {n a b : ℕ+} {ψ : Cube → Bool} (d : AxisTorusDefect n a b 2 ψ)
    (φ : Cube → Bool) (x v : ℤ × ℤ) (q : ℤ × ℤ)
    (hφ : ∀ c, φ (c + physicalPeriods n a b q) = φ c)
    (hne : (referenceOccupiedParams φ x).Nonempty)
    (hbdd : BddAbove (referenceOccupiedParams φ x)) :
    let t := physicalPeriods n a b q
    let c := referenceCube φ x
    let c' := referenceCube φ (x + diagProj t)
    ((v.1 + t.1, v.2 + t.2.1) - (c'.1, c'.2.1),
      interfaceColumnTransitionDataOf
        (fun k => d.configuration (v.1 + t.1, v.2 + t.2.1, k)) c'.2.2) =
    (v - (c.1, c.2.1),
      interfaceColumnTransitionDataOf (fun k => d.configuration (v.1, v.2, k)) c.2.2) := by
  dsimp only
  rw [referenceCube_add_period φ _ hφ x hne hbdd]
  apply Prod.ext
  · apply Prod.ext <;> simp
  · exact interfaceGroupThirdStageColumn_physicalPeriod d v (referenceCube φ x).2.2 q

/-- A copied support column has the planar relative record at every physical
period representative. -/
theorem interfaceCopiedFamily_relative_physicalPeriod_of_support
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (d : InterfaceFinitePlanarVerticalDefect H.lower.finalState.1) (hd : d ∈ H.vertical)
    (v : ℤ × ℤ) (hv : v ∈ axisDefectSupport 2 d.1.1 H.lower.finalState.1)
    (ref : Cube → Bool) (x : ℤ × ℤ) (q : ℤ × ℤ)
    (href : ∀ c, ref (c + physicalPeriods n a b q) = ref c)
    (hne : (referenceOccupiedParams ref x).Nonempty)
    (hbdd : BddAbove (referenceOccupiedParams ref x)) :
    ∃ e ∈ interfaceCopiedFamily ch H hlow hvert,
      (v.1 + (physicalPeriods n a b q).1, v.2 + (physicalPeriods n a b q).2.1) ∈
        axisSupportLift 2 e.support ∧
      let t := physicalPeriods n a b q
      let c := referenceCube ref x
      let c' := referenceCube ref (x + diagProj t)
      ((v.1 + t.1, v.2 + t.2.1) - (c'.1, c'.2.1),
        interfaceColumnTransitionDataOf
          (fun k => e.configuration (v.1 + t.1, v.2 + t.2.1, k)) c'.2.2) =
      (v - (c.1, c.2.1),
        interfaceColumnTransitionDataOf (fun k => d.1.1 (v.1, v.2, k)) c.2.2) := by
  let e := interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T
    ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
    (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
    (interfaceLocalFinal_antitone ch H hlow) (interfaceLocalVerticalOf ch H hlow hvert d hd)
  have he : e ∈ interfaceCopiedFamily ch H hlow hvert := by
    apply (mem_interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
      ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
      (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow)
      (interfaceLocalVerticalFamily ch H hlow hvert) e).mpr
    exact ⟨_, (mem_interfaceLocalVerticalFamily ch H hlow hvert _).mpr ⟨d, hd, rfl⟩, rfl⟩
  have hs : v ∈ axisSupportLift 2 e.support := by
    change (QuotientAddGroup.mk v : AxisSquareTorus n a b 2) ∈ e.support
    rw [interfaceCopyVerticalDefect_support]
    exact ⟨v, hv, rfl⟩
  refine ⟨e, he, ?_, ?_⟩
  · have h := (axisSupportLift_add_physicalPeriod 2 e.support (v.1, v.2, 0) q).mpr hs
    simpa [axisPlanePoint] using h
  · have hrecord := interfaceCopyVerticalDefect_transitionData_of_support
      ch H hlow hvert d hd v hv (referenceCube ref x).2.2
    exact (interfaceGroupThirdStageColumn_relative_physicalPeriod e ref x v q href hne hbdd).trans
      (congrArg (fun z => (v - ((referenceCube ref x).1, (referenceCube ref x).2.1), z)) hrecord)

end
end TiltedIsing.Impl.Interface
