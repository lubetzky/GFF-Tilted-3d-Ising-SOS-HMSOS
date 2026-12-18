-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeAtom

/-! # Recovery of regrouped chart observations

The restricted observation retains complete groups and their expanded components
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). Decode each atom code at both nesting levels.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Decode each atom code while retaining the component and group nesting. -/
def interfaceKernelLawDecodeGroups
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (G : Finset (Finset (Finset (Finset Cube)))) :=
  G.image (fun g => g.image (fun d => d.image (interfaceKernelLawDecodeAtom (hφ := hφ) ch)))

/-- A localized regrouped observation is recovered at every nesting level. -/
theorem interfaceKernelLawDecodeGroups_code
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (G : Finset (Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ))))
    (hG : ∀ g ∈ G, ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch) :
    interfaceKernelLawDecodeGroups ch (interfaceChartObservationCode ch G) =
      G.image (fun g => g.image (fun d => d.image some)) := by
  unfold interfaceKernelLawDecodeGroups interfaceChartObservationCode
  rw [Finset.image_image]
  apply Finset.image_congr
  intro g hg
  dsimp only [Function.comp_apply]
  rw [Finset.image_image]
  apply Finset.image_congr
  intro d hd
  dsimp only [Function.comp_apply]
  exact interfaceKernelLawDecodeAtom_image ch d (hG g hg d hd)

/-- The nested code distinguishes localized complete group observations. -/
theorem interfaceChartObservationCode_injOn_localized
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b) :
    Set.InjOn (interfaceChartObservationCode (hφ := hφ) ch)
      {G | ∀ g ∈ G, ∀ d ∈ g, ∀ z ∈ d, InterfaceHistoryLocalized z.history ch} := by
  intro G hG H hH hcode
  have h := congrArg (interfaceKernelLawDecodeGroups (φ := φ) (hφ := hφ) ch) hcode
  rw [interfaceKernelLawDecodeGroups_code ch G hG,
    interfaceKernelLawDecodeGroups_code ch H hH] at h
  exact (Finset.image_injective (Finset.image_injective
    (Finset.image_injective (Option.some_injective _)))) h

end
end TiltedIsing.Impl.Interface
