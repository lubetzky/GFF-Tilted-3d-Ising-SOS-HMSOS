-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWitnessBranchLocality

/-! # Transport of the low-cost witness branch

The low-cost test in §4 [`sec:model-grassmann`] compares the size of the expanded component
with its allocated excess. This isolates the numerical data needed to identify
that test across two embedded charts.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- An equivalence of the expanded footprints preserves their size. -/
theorem interfaceExpandedComponentPattern_card_eq_of_equiv
    {n Θ₁ Θ₂ n' Θ₁' Θ₂' : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (M' : RootingVolumeTorusTiling n' Θ₁' Θ₂')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (e : ↥(interfaceExpandedComponentPattern M B) ≃
      ↥(interfaceExpandedComponentPattern M' B')) :
    (interfaceExpandedComponentPattern M B).card =
      (interfaceExpandedComponentPattern M' B').card := by
  simpa using Fintype.card_congr e

/-- A bijection of component atoms preserving their allocated energies preserves
the total excess used in the witness test. -/
theorem interfaceExpandedComponentExcess_eq_of_atom_equiv
    {n Θ₁ Θ₂ n' Θ₁' Θ₂' : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (M' : RootingVolumeTorusTiling n' Θ₁' Θ₂')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (e : ↥B ≃ ↥B')
    (henergy : ∀ a : ↥B, interfaceProposedGroupEnergy a.1 =
      interfaceProposedGroupEnergy (e a).1) :
    interfaceExpandedComponentExcess M B = interfaceExpandedComponentExcess M' B' := by
  unfold interfaceExpandedComponentExcess
  apply Finset.sum_bij (fun a ha => (e ⟨a, ha⟩).1)
  · intro a ha
    exact (e ⟨a, ha⟩).2
  · intro a ha b hb hab
    exact Subtype.mk.inj (e.injective (Subtype.ext hab))
  · intro b hb
    refine ⟨(e.symm ⟨b, hb⟩).1, (e.symm ⟨b, hb⟩).2, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)
  · intro a ha
    exact henergy ⟨a, ha⟩

/-- Equal expanded-pattern sizes and allocated excesses give the same
low-cost decision, independently of the ambient periods. -/
theorem interfaceExpandedComponentLowCost_iff_of_card_excess_eq
    (β : ℝ) {n Θ₁ Θ₂ n' Θ₁' Θ₂' : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (M' : RootingVolumeTorusTiling n' Θ₁' Θ₂')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (hcard : (interfaceExpandedComponentPattern M B).card =
      (interfaceExpandedComponentPattern M' B').card)
    (hexcess : interfaceExpandedComponentExcess M B =
      interfaceExpandedComponentExcess M' B') :
    InterfaceExpandedComponentLowCost β M B ↔ InterfaceExpandedComponentLowCost β M' B' := by
  unfold InterfaceExpandedComponentLowCost
  rw [hcard, hexcess]

end
end TiltedIsing.Impl.Interface
