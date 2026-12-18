-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeCopiedSupport

/-! # Identity of copied vertical defects

The copied-family correspondence retains the identity of the planar defect,
which is needed when restricting the correspondence to a group
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- Every member of the copied family is the copy of a unique planar member. -/
theorem interfaceCopiedFamily_existsUnique_preimage
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (e : AxisTorusDefect n a b 2 (fun c => (LocalCopy.copy _ _ (ch.W : Set Cube)
      (interfaceLocalFinal ch H hlow)).1 (QuotientAddGroup.mk c)))
    (he : e ∈ interfaceCopiedFamily ch H hlow hvert) :
    ∃! d : {d // d ∈ H.vertical},
      interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T
        ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
        (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
        (interfaceLocalFinal_antitone ch H hlow)
        (interfaceLocalVerticalOf ch H hlow hvert d.1 d.2) = e := by
  obtain ⟨z, hz, heq⟩ := (mem_interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube) ch.T
    ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
    (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
    (interfaceLocalFinal_antitone ch H hlow) (interfaceLocalVerticalFamily ch H hlow hvert) e).mp he
  obtain ⟨d, hd, rfl⟩ := (mem_interfaceLocalVerticalFamily ch H hlow hvert z).mp hz
  refine ⟨⟨d, hd⟩, heq, ?_⟩
  intro d' hd'
  apply Subtype.ext
  have hh := (interfaceCopyVerticalDefect_injective φ hφ (ch.W : Set Cube) ch.T
    ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
    (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
    (interfaceLocalFinal_antitone ch H hlow)) (hd'.trans heq.symm)
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z => z.1.1) hh

/-- A support column determines a unique planar defect together with a
planar representative of that column. -/
theorem interfaceCopiedFamily_support_unique_preimage
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (e : AxisTorusDefect n a b 2 (fun c => (LocalCopy.copy _ _ (ch.W : Set Cube)
      (interfaceLocalFinal ch H hlow)).1 (QuotientAddGroup.mk c)))
    (he : e ∈ interfaceCopiedFamily ch H hlow hvert)
    (v : ℤ × ℤ) (hv : v ∈ axisSupportLift 2 e.support) :
    ∃! d : {d // d ∈ H.vertical},
      interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T
        ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
        (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
        (interfaceLocalFinal_antitone ch H hlow)
        (interfaceLocalVerticalOf ch H hlow hvert d.1 d.2) = e ∧
      ∃ w ∈ axisDefectSupport 2 d.1.1.1 H.lower.finalState.1,
        (QuotientAddGroup.mk w : AxisSquareTorus n a b 2) = QuotientAddGroup.mk v := by
  obtain ⟨d, hd, huniq⟩ := interfaceCopiedFamily_existsUnique_preimage ch H hlow hvert e he
  have hv' : (QuotientAddGroup.mk v : AxisSquareTorus n a b 2) ∈ e.support := hv
  rw [← hd, interfaceCopyVerticalDefect_support] at hv'
  obtain ⟨w, hw, hwv⟩ := hv'
  exact ⟨d, ⟨hd, w, hw, hwv⟩, fun d' hd' => huniq d' hd'.1⟩

/-- The unique planar preimage of a copied defect carries a representative
of each support column with the same transition record. -/
theorem interfaceCopiedFamily_support_unique_preimage_record
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (e : AxisTorusDefect n a b 2 (fun c => (LocalCopy.copy _ _ (ch.W : Set Cube)
      (interfaceLocalFinal ch H hlow)).1 (QuotientAddGroup.mk c)))
    (he : e ∈ interfaceCopiedFamily ch H hlow hvert)
    (v : ℤ × ℤ) (hv : v ∈ axisSupportLift 2 e.support) (height : ℤ) :
    ∃! d : {d // d ∈ H.vertical},
      interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T
        ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
        (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
        (interfaceLocalFinal_antitone ch H hlow)
        (interfaceLocalVerticalOf ch H hlow hvert d.1 d.2) = e ∧
      ∃ w ∈ axisDefectSupport 2 d.1.1.1 H.lower.finalState.1,
        (QuotientAddGroup.mk w : AxisSquareTorus n a b 2) = QuotientAddGroup.mk v ∧
        interfaceColumnTransitionDataOf (fun k => e.configuration (w.1, w.2, k)) height =
          interfaceColumnTransitionDataOf (fun k => d.1.1.1 (w.1, w.2, k)) height := by
  obtain ⟨d, ⟨hd, w, hw, hwv⟩, huniq⟩ :=
    interfaceCopiedFamily_support_unique_preimage ch H hlow hvert e he v hv
  refine ⟨d, ⟨hd, w, hw, hwv, ?_⟩, ?_⟩
  · rw [← hd]
    exact interfaceCopyVerticalDefect_transitionData_of_support ch H hlow hvert d.1 d.2 w hw height
  · intro d' hd'
    obtain ⟨heq, w', hw', hwv', _⟩ := hd'
    exact huniq d' ⟨heq, w', hw', hwv'⟩

end
end TiltedIsing.Impl.Interface
