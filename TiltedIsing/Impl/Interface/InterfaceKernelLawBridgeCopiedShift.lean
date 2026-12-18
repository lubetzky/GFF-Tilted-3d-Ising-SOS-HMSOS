-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeCopiedColumn

/-! # Relative records of copied vertical columns

The third-stage column and its reference height must be shifted together when
comparing records at different representatives (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}

/-- A copied family member has the same relative transition record after a
common vertical shift of the column and its reference height. -/
theorem interfaceCopiedFamily_transitionData_shift_of_support
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (d : InterfaceFinitePlanarVerticalDefect H.lower.finalState.1) (hd : d ∈ H.vertical)
    (v : ℤ × ℤ) (hv : v ∈ axisDefectSupport 2 d.1.1 H.lower.finalState.1)
    (height t : ℤ) :
    ∃ e ∈ interfaceCopiedFamily ch H hlow hvert,
      interfaceColumnTransitionDataOf (fun k => e.configuration (v.1, v.2, k - t))
          (height + t) =
        interfaceColumnTransitionDataOf (fun k => d.1.1 (v.1, v.2, k)) height := by
  obtain ⟨e, he, hrecord⟩ :=
    interfaceCopiedFamily_transitionData_of_support ch H hlow hvert d hd v hv height
  refine ⟨e, he, ?_⟩
  exact (interfaceColumnTransitionDataOf_shift
    (fun k => e.configuration (v.1, v.2, k)) height t).trans hrecord

/-- A physical period of an actual vertical defect preserves the relative
transition record when the reference height is shifted by the period's vertical
component. -/
theorem interfaceGroupThirdStageColumn_physicalPeriod
    {ψ : Cube → Bool} (d : AxisTorusDefect n a b 2 ψ)
    (v : ℤ × ℤ) (height : ℤ) (q : ℤ × ℤ) :
    let p := physicalPeriods n a b q
    interfaceColumnTransitionDataOf
      (fun k => d.configuration (v.1 + p.1, v.2 + p.2.1, k))
      (height + p.2.2) =
    interfaceColumnTransitionDataOf (fun k => d.configuration (v.1, v.2, k)) height := by
  dsimp only
  rcases d.periodicBubbleFree with ⟨L, hL, _⟩
  have hcol : (fun k => d.configuration
      (v.1 + (physicalPeriods n a b q).1, v.2 + (physicalPeriods n a b q).2.1, k)) =
      (fun k => d.configuration (v.1, v.2, k - (physicalPeriods n a b q).2.2)) := by
    funext k
    have hp := tiltedConfigs_periodic_physicalPeriod hL q
      (v.1, v.2, k - (physicalPeriods n a b q).2.2)
    change d.configuration (v.1 + (physicalPeriods n a b q).1,
      v.2 + (physicalPeriods n a b q).2.1,
      k - (physicalPeriods n a b q).2.2 + (physicalPeriods n a b q).2.2) = _ at hp
    simpa only [sub_add_cancel] using hp
  rw [hcol]
  exact interfaceColumnTransitionDataOf_shift
    (fun k => d.configuration (v.1, v.2, k)) height (physicalPeriods n a b q).2.2

/-- A planar support column and every physical-period translate of its
copied family member have identical relative transition data. -/
theorem interfaceCopiedFamily_transitionData_physicalPeriod_of_support
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (d : InterfaceFinitePlanarVerticalDefect H.lower.finalState.1) (hd : d ∈ H.vertical)
    (v : ℤ × ℤ) (hv : v ∈ axisDefectSupport 2 d.1.1 H.lower.finalState.1)
    (height : ℤ) (q : ℤ × ℤ) :
    ∃ e ∈ interfaceCopiedFamily ch H hlow hvert,
      let p := physicalPeriods n a b q
      interfaceColumnTransitionDataOf
        (fun k => e.configuration (v.1 + p.1, v.2 + p.2.1, k)) (height + p.2.2) =
        interfaceColumnTransitionDataOf (fun k => d.1.1 (v.1, v.2, k)) height := by
  obtain ⟨e, he, hrecord⟩ :=
    interfaceCopiedFamily_transitionData_of_support ch H hlow hvert d hd v hv height
  exact ⟨e, he, (interfaceGroupThirdStageColumn_physicalPeriod e v height q).trans hrecord⟩

end
end TiltedIsing.Impl.Interface
