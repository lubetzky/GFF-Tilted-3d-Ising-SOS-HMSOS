-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartObservationFaithful

/-! # Recovering localized atoms from their chart code

The restricted kernel records complete geometric groups (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
For a fixed reference and chart, the changed-cube code determines each localized
atom, including its three stages. This is one step toward the site-indexed
joint-limit encoding of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Recover a localized atom from a code, when the code is realized on the chart. -/
def interfaceKernelLawDecodeAtom
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b) (code : Finset Cube) :
    Option (@InterfaceProposedGroupHistory n a b φ hφ) :=
  if h : ∃ z, InterfaceHistoryLocalized z.history ch ∧ interfaceChartAtomCode ch z = code then
    some (Classical.choose h)
  else none

/-- The decoder recovers every localized atom, including its intermediate stages. -/
theorem interfaceKernelLawDecodeAtom_code
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b) (z : @InterfaceProposedGroupHistory n a b φ hφ)
    (hz : InterfaceHistoryLocalized z.history ch) :
    interfaceKernelLawDecodeAtom ch (interfaceChartAtomCode ch z) = some z := by
  have h : ∃ w, InterfaceHistoryLocalized w.history ch ∧
      interfaceChartAtomCode ch w = interfaceChartAtomCode ch z := ⟨z, hz, rfl⟩
  rw [interfaceKernelLawDecodeAtom, dif_pos h]
  congr 1
  exact interfaceChartAtomCode_injOn_localized ch (Classical.choose_spec h).1 hz
    (Classical.choose_spec h).2

/-- Decoding the code of a finite localized atom family preserves the entire family. -/
theorem interfaceKernelLawDecodeAtom_image
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1}
    (ch : InterfaceHistoryChart n a b)
    (S : Finset (@InterfaceProposedGroupHistory n a b φ hφ))
    (hS : ∀ z ∈ S, InterfaceHistoryLocalized z.history ch) :
    (S.image (interfaceChartAtomCode ch)).image (interfaceKernelLawDecodeAtom ch) =
      S.image some := by
  rw [Finset.image_image]
  apply Finset.image_congr
  intro z hz
  exact interfaceKernelLawDecodeAtom_code ch z (hS z hz)

end
end TiltedIsing.Impl.Interface
