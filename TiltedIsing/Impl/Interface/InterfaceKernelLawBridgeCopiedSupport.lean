-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeReferencePeriod

/-! # Representatives of copied vertical support columns

The copied third-stage family has no support columns other than quotient
images of planar defect columns (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- Every support column of a copied defect comes from a planar support
column with the same transverse quotient and the same transition record at
the planar representative. -/
theorem interfaceCopiedFamily_support_representative
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (e : AxisTorusDefect n a b 2 (fun c => (LocalCopy.copy _ _ (ch.W : Set Cube)
      (interfaceLocalFinal ch H hlow)).1 (QuotientAddGroup.mk c)))
    (he : e ∈ interfaceCopiedFamily ch H hlow hvert)
    (v : ℤ × ℤ) (hv : v ∈ axisSupportLift 2 e.support) (height : ℤ) :
    ∃ d ∈ H.vertical, ∃ w ∈ axisDefectSupport 2 d.1.1 H.lower.finalState.1,
      (QuotientAddGroup.mk w : AxisSquareTorus n a b 2) = QuotientAddGroup.mk v ∧
      interfaceColumnTransitionDataOf (fun k => e.configuration (w.1, w.2, k)) height =
        interfaceColumnTransitionDataOf (fun k => d.1.1 (w.1, w.2, k)) height := by
  obtain ⟨z, hz, heq⟩ := (mem_interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube) ch.T
    ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
    (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
    (interfaceLocalFinal_antitone ch H hlow) (interfaceLocalVerticalFamily ch H hlow hvert) e).mp he
  obtain ⟨d, hd, rfl⟩ := (mem_interfaceLocalVerticalFamily ch H hlow hvert z).mp hz
  change (QuotientAddGroup.mk v : AxisSquareTorus n a b 2) ∈ e.support at hv
  subst e
  rw [interfaceCopyVerticalDefect_support] at hv
  obtain ⟨w, hw, hwv⟩ := hv
  exact ⟨d, hd, w, hw, hwv,
    interfaceCopyVerticalDefect_transitionData_of_support ch H hlow hvert d hd w hw height⟩

end
end TiltedIsing.Impl.Interface
