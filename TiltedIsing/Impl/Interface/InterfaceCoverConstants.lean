-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicProposition

/-! # The absolute constants of the three-stage stack cover

See the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`] (proof of `prop:interface-mixed-envelopes`): "Thus the number of pieces is at most `75 Σ_D|D| ≤ 75E/2` and their
multiplicity is at most `3·25 = 75`. … `prop:stack-witness`, `prop:periodic-witness` give the witness bounds."  The cover of an expanded component has at most `78 E` pieces
(`75 E` for the base cover, `3 E` added singletons) and multiplicity at most `76`, so the periodic
witness proposition is applied with `C₀ = 78`; `interfaceCoverC` and `interfaceCoverc` are its
absolute constants (`periodicWitness_of_cover`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge
noncomputable section

theorem exists_interfaceCoverConstants :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ PeriodicWitnessCover C c 78 :=
  periodicWitness_of_cover 78 (by norm_num)

/-- The witness constant of the three-stage cover (`C₀ = 78`). -/
def interfaceCoverC : ℝ := Classical.choose exists_interfaceCoverConstants

/-- The systole constant of the three-stage cover (`C₀ = 78`). -/
def interfaceCoverc : ℝ := Classical.choose (Classical.choose_spec exists_interfaceCoverConstants)

theorem interfaceCover_spec :
    0 < interfaceCoverC ∧ 0 < interfaceCoverc ∧
      PeriodicWitnessCover interfaceCoverC interfaceCoverc 78 :=
  Classical.choose_spec (Classical.choose_spec exists_interfaceCoverConstants)

end
end TiltedIsing.Impl.Interface
end
