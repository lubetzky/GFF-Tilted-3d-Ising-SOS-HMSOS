-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeColumnShift
public import TiltedIsing.Impl.Interface.InterfaceHistoryCopy

/-! # Copied vertical columns

The transverse chart embeds entire vertical fibers, allowing the joint encoder's
transition record (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]) to be read on the
planar defect state.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}

/-- A copied vertical defect has the same complete transition record on every
fiber in the chart's vertical transverse domain. -/
theorem interfaceCopyVerticalDefect_transitionData
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (d : InterfaceFinitePlanarVerticalDefect H.lower.finalState.1) (hd : d ∈ H.vertical)
    (v : ℤ × ℤ) (hv : v ∈ ch.V 2) (height : ℤ) :
    interfaceColumnTransitionDataOf
      (fun k => (interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T
        ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
        (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
        (interfaceLocalFinal_antitone ch H hlow)
        (interfaceLocalVerticalOf ch H hlow hvert d hd)).configuration (v.1, v.2, k)) height =
    interfaceColumnTransitionDataOf (fun k => d.1.1 (v.1, v.2, k)) height := by
  congr 1
  funext k
  rw [interfaceCopyVerticalDefect_configuration]
  exact LocalCopy.copy_on_neighborhood _ _ _ (ch.squares 2)
    (sosSmallLocality_cylinderEmbedding n a b 2 (ch.V 2) (ch.transverse_inj 2))
    (interfaceLocalVerticalOf ch H hlow hvert d hd).1 (by simpa [axisPlanePoint] using hv)

/-- Every planar support fiber lies in the chart, so its copied transition
record agrees with the original record. -/
theorem interfaceCopyVerticalDefect_transitionData_of_support
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (d : InterfaceFinitePlanarVerticalDefect H.lower.finalState.1) (hd : d ∈ H.vertical)
    (v : ℤ × ℤ) (hv : v ∈ axisDefectSupport 2 d.1.1 H.lower.finalState.1)
    (height : ℤ) :
    interfaceColumnTransitionDataOf
      (fun k => (interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T
        ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
        (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
        (interfaceLocalFinal_antitone ch H hlow)
        (interfaceLocalVerticalOf ch H hlow hvert d hd)).configuration (v.1, v.2, k)) height =
    interfaceColumnTransitionDataOf (fun k => d.1.1 (v.1, v.2, k)) height := by
  have hv' : v ∈ axisDefectSupport 2 (interfaceLocalVerticalOf ch H hlow hvert d hd).1.1
      (interfaceLocalFinal ch H hlow).1 := hv
  obtain ⟨c, hc, rfl⟩ := sosSmallLocality_lifted_pair_support_subset φ (ch.W : Set Cube) 2
    (interfaceLocalVerticalOf ch H hlow hvert d hd).1 (interfaceLocalFinal ch H hlow) hv'
  exact interfaceCopyVerticalDefect_transitionData ch H hlow hvert d hd _ (ch.squares 2 hc) height

/-- Each planar vertical defect has a member of the copied family with the
same transition record on each of its support fibers. -/
theorem interfaceCopiedFamily_transitionData_of_support
    (ch : InterfaceHistoryChart n a b)
    (H : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ))
    (hlow : H.lower.modificationWindow ⊆ ch.W)
    (hvert : ∀ d ∈ H.vertical, ∀ c, c ∉ ch.W → d.1.1 c = H.lower.finalState.1 c)
    (d : InterfaceFinitePlanarVerticalDefect H.lower.finalState.1) (hd : d ∈ H.vertical)
    (v : ℤ × ℤ) (hv : v ∈ axisDefectSupport 2 d.1.1 H.lower.finalState.1)
    (height : ℤ) :
    ∃ e ∈ interfaceCopiedFamily ch H hlow hvert,
      interfaceColumnTransitionDataOf (fun k => e.configuration (v.1, v.2, k)) height =
        interfaceColumnTransitionDataOf (fun k => d.1.1 (v.1, v.2, k)) height := by
  let e := interfaceCopyVerticalDefect φ hφ (ch.W : Set Cube) ch.T
    ch.W.finite_toSet ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2)
    (ch.star 2) (ch.transverse_inj 2) (interfaceLocalFinal ch H hlow)
    (interfaceLocalFinal_antitone ch H hlow) (interfaceLocalVerticalOf ch H hlow hvert d hd)
  refine ⟨e, ?_, interfaceCopyVerticalDefect_transitionData_of_support ch H hlow hvert d hd v hv height⟩
  apply (mem_interfaceCopiedVerticalFamily φ hφ (ch.W : Set Cube) ch.T ch.W.finite_toSet
    ch.sheet_subset ch.inj (ch.V 2) (ch.squares 2) (ch.star 2) (ch.transverse_inj 2)
    (interfaceLocalFinal ch H hlow) (interfaceLocalFinal_antitone ch H hlow)
    (interfaceLocalVerticalFamily ch H hlow hvert) e).mpr
  exact ⟨_, (mem_interfaceLocalVerticalFamily ch H hlow hvert _).mpr ⟨d, hd, rfl⟩, rfl⟩

end
end TiltedIsing.Impl.Interface
