-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.V2.Defs.TorusCoefficient
public import TiltedIsing.Impl.V2.ContractibleLift
public import TiltedIsing.Impl.V2.ContractibleLiftExtendable

/-! # The torus coefficient of a contractible pattern

For a contractible torus pattern, `torusCoefficient` is the plane coefficient of every
planar lift ( item 7; §1 [`sec:intro`]). -/

public section

namespace TiltedIsing.V2

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge

/-- The torus coefficient of a contractible pattern equals the plane coefficient of any
planar pattern that projects onto it. -/
theorem torusCoefficient_eq_of_contractible (c : GasCoeff) {T : RGTorusShape}
    {P : RGTorusPattern T} (hP : IsContractible T P) {Q : RGPlanarPattern}
    (hQ : torusFirstStepPlanarPatternProjection T Q = some P) :
    torusCoefficient c T P = planeCoefficient c.1 Q := by
  have hex : ∃ R, torusFirstStepPlanarPatternProjection T R = some P := ⟨Q, hQ⟩
  rw [torusCoefficient, dite_eq_left (And.intro hP hex)]
  have ht := rgPlanarTranslationRelated_of_contractible hP (Classical.choose_spec hex) hQ
  have he := hmsosRgPlanarExtendable_iff_of_translationRelated ht
  unfold planeCoefficient
  by_cases h : HmsosRgPlanarExtendable Q
  · rw [dite_eq_left (he.mpr h), dite_eq_left h]
    exact c.2.2 _ _ ht
  · rw [dite_eq_right (mt he.mp h), dite_eq_right h]

end TiltedIsing.V2

end
