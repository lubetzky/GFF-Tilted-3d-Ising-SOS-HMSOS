-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWitnessCostTransport

/-! # High-cost enlargement across periods

The enlargement of §4 [`sec:model-grassmann`] equals the expanded pattern off the
low-cost branch. The comparison below isolates this part of chart locality;
it does not assert transport of the constructed low-cost witness.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- Corresponding faces have the same enlargement membership off the low-cost
branch, when the expanded patterns and their costs correspond. -/
theorem interfaceWitnessEnlargement_mem_iff_of_highCost_correspondence
    {C₀ C₁ : ℕ} (U : InterfacePerturbation C₀) (V : InterfacePerturbation C₁)
    (β : ℝ) {n Θ₁ Θ₂ n' Θ₁' Θ₂' : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (M' : RootingVolumeTorusTiling n' Θ₁' Θ₂')
    (B : Finset (InterfaceAtomOf M)) (B' : Finset (InterfaceAtomOf M'))
    (q : InterfaceFaceOf n Θ₁ Θ₂) (q' : InterfaceFaceOf n' Θ₁' Θ₂')
    (hcard : (interfaceExpandedComponentPattern M B).card =
      (interfaceExpandedComponentPattern M' B').card)
    (hexcess : interfaceExpandedComponentExcess M B = interfaceExpandedComponentExcess M' B')
    (hpattern : q ∈ interfaceExpandedComponentPattern M B ↔
      q' ∈ interfaceExpandedComponentPattern M' B')
    (hhigh : ¬ InterfaceExpandedComponentLowCost β M B) :
    q ∈ interfaceWitnessEnlargement U β M B ↔
      q' ∈ interfaceWitnessEnlargement V β M' B' := by
  have hhigh' : ¬ InterfaceExpandedComponentLowCost β M' B' := by
    intro h
    exact hhigh ((interfaceExpandedComponentLowCost_iff_of_card_excess_eq
      β M M' B B' hcard hexcess).mpr h)
  rw [interfaceWitnessEnlargement_of_not_lowCost U β M B hhigh,
    interfaceWitnessEnlargement_of_not_lowCost V β M' B' hhigh']
  exact hpattern

end
end TiltedIsing.Impl.Interface
