-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.StackCoverTheorem

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris

noncomputable section

/-- Every nonempty carried history component has excess at least two. The component contains a
defect, and the direction-specific axis-to-quotient energy identities transfer the two-squares-per-defect estimate (§2.2 [`sec:enumeration`]; the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem sosComponentTotalExcess_ge_two {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    2 ≤ sosComponentTotalExcess h C := by
  exact sosComponentTotalExcess_ge_two_of_quotientEnergy h C
    (fun a => axisDefectQuotientEnergyIdentity_axisZero a.1)
    (fun g => axisDefectQuotientEnergyIdentity_axisOne g.1)

/-- The torus branch of the fat-witness construction is unconditional. The axis quotient energy
bridge removes the only conditional energy input to the periodic witness helper; geometry and
entropy are supplied by the periodic stack-witness theorem
(Proposition 3.21 [`prop:sos-witness`]). -/
theorem sosWitness_periodic {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    ∃ Cw cw : ℝ, 0 < Cw ∧ 0 < cw ∧
      ∀ R L B : ℝ, 2 ≤ R → Cw * R ^ 2 ≤ L → Cw * L ≤ B →
        R ≤ cw * flatTorusSystole n Θ₁ Θ₂ →
        B * sosComponentTotalExcess h C ≤
          (sosStackCoverComponentPeriodicTiles h C).card →
        ∃ W : Finset (PeriodicTile n Θ₁ Θ₂),
          PeriodicStackWitnessConclusion n Θ₁ Θ₂ Cw cw R L B
            (surfacePlaquetteImage φ.1)
            (sosStackCoverComponentPeriodicTiles h C) W
            (sosStackCoverComponentPeriodicPieces h C) := by
  exact sosWitness_periodic_of_quotientEnergy h C
    (fun a => axisDefectQuotientEnergyIdentity_axisZero a.1)
    (fun g => axisDefectQuotientEnergyIdentity_axisOne g.1)

/-!
## Unconditional energy and periodic witness bridges

### `sosComponentTotalExcess_ge_two`

```lean
theorem sosComponentTotalExcess_ge_two {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    2 ≤ sosComponentTotalExcess h C
```

* `h` and `C` are a carried history and one of its connected components.
* The conclusion is the source proof's `E ≥ 1` requirement in the proof of Proposition 3.21 [`prop:sos-witness`], strengthened to
  `E ≥ 2` by the per-defect support estimate at §2.2 [`sec:enumeration`].
* The direction-zero and direction-one quotient identities are proved inputs to the helper,
  not hypotheses of this declaration.

### `sosWitness_periodic`

```lean
theorem sosWitness_periodic {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) :
    ∃ Cw cw : ℝ, 0 < Cw ∧ 0 < cw ∧
      ∀ R L B : ℝ, 2 ≤ R → Cw * R ^ 2 ≤ L → Cw * L ≤ B →
        R ≤ cw * flatTorusSystole n Θ₁ Θ₂ →
        B * sosComponentTotalExcess h C ≤
          (sosStackCoverComponentPeriodicTiles h C).card →
        ∃ W : Finset (PeriodicTile n Θ₁ Θ₂),
          PeriodicStackWitnessConclusion n Θ₁ Θ₂ Cw cw R L B
            (surfacePlaquetteImage φ.1)
            (sosStackCoverComponentPeriodicTiles h C) W
            (sosStackCoverComponentPeriodicPieces h C)
```

* `h` and `C` fix the carried history and its component.
* The scale, length, budget, systole, and mass hypotheses are the torus clauses of
  `prop:sos-witness` at Proposition 3.21 [`prop:sos-witness`].
* The conclusion is the deterministic periodic enlargement and its periodic geometric and
  entropy bounds; the planar enlargement clause remains a separate assembly step.
* Both direction-specific quotient-energy identities are supplied by proved bridge theorems;
  this declaration has no extra energy premise.

-/

end

end TiltedIsing.Impl.Sos

end
