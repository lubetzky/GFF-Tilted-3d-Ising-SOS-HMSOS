-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceWitnessEnlargement

/-! # The witness-existence branch in the admissible regime

The enlargement of §4 [`sec:model-grassmann`] tests for a six-class witness. For a
compatible component with connected footprint and the periodic-witness
smallness condition, this test is exactly the low-cost test. Thus comparison
of the two branches across charts only requires comparison of low cost; the
witness construction itself still needs to be transported.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- In the regime of the periodic witness theorem, witness existence is
exactly the low-cost condition. -/
theorem interfaceWitnessAt_exists_iff_lowCost_of_admissible :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
        (B : Finset (InterfaceAtomOf M)),
        InterfaceAtomsCompatible B →
        ((honeycombTorus n Θ₁ Θ₂).induce (interfaceQuotientPatternTriangles
          ((interfaceExpandedComponentPattern M B : Finset (InterfaceFaceOf n Θ₁ Θ₂)) :
            Set (InterfaceFaceOf n Θ₁ Θ₂)))).Connected →
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ((∃ W, InterfaceWitnessAt U β M B W) ↔ InterfaceExpandedComponentLowCost β M B) := by
  obtain ⟨β₀, hβ₀⟩ := interface_witnessAt_exists
  refine ⟨β₀, fun {C₀} U β hβ {n Θ₁ Θ₂} M B hcompat hconn hsys => ?_⟩
  constructor
  · rintro ⟨W, hW⟩
    exact hW.1
  · exact hβ₀ U β hβ M B hcompat hconn hsys

end
end TiltedIsing.Impl.Interface
