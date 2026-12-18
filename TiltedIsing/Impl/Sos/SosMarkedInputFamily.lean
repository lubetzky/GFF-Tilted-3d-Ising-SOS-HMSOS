-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosEnlargedCoefficients
public import TiltedIsing.Impl.RG.MarkedWitnessFamily

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Lozenge

/-- One fixed enlargement of the torus SOS witness constant, with enough numerical room for
the remainder and exceptional-orientation budgets when two six-class presentations are
combined (§4 [`sec:model-grassmann`]). -/
noncomputable def sosMarkedWitnessConstant : ℝ :=
  12 * max sosWitnessTorusRadiusConstant 1

/-- The fixed SOS witness constant dominates the twelve-fold budget incurred by combining two
families (§4 [`sec:model-grassmann`]). -/
theorem sosMarkedWitnessConstant_properties :
    0 < sosMarkedWitnessConstant ∧
      12 * sosWitnessTorusRadiusConstant ≤ sosMarkedWitnessConstant := by
  constructor
  · unfold sosMarkedWitnessConstant
    positivity
  · unfold sosMarkedWitnessConstant
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)

/-- The source SOS six-class family `W_n^sos` (§4 [`sec:model-grassmann`]).
Its members are distinct torus patterns admitting a periodic six-class presentation with the
fixed direction labels, remainder fraction `C_*(β^(-1/10)+L/B)`, exceptional-orientation
fraction `C_*R^2/L`, and size at least `B=ceil(sqrt β)`. The presentation is existential, so
different presentations do not create duplicate family members. -/
noncomputable def sosMarkedWitnessFamily (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  TiltedIsing.Impl.RG.markedWitnessFamily sosMarkedWitnessConstant β n Θ₁ Θ₂

/-- A member of the SOS six-class family is a connected torus matching of at least the source
size threshold (§4 [`sec:model-grassmann`]). -/
theorem sosMarkedWitnessFamily_properties {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))}
    (hW : W ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂) :
    historyBudget β ≤ W.card ∧ TorusPatterns.IsLozengeMatching W ∧
      ((honeycombTorus n Θ₁ Θ₂).induce
        (TorusPatterns.lozengePatternSupport W : Set _)).Connected := by
  exact TiltedIsing.Impl.RG.markedWitnessFamily_properties hW

/-- The fixed SOS enlargement dominates the aggregate remainder and exceptional-orientation
budgets from two source witnesses (§4 [`sec:model-grassmann`]). This numerical
budget lemma is the scale input used when the six-class union construction combines two
families. -/
theorem sosMarkedWitnessConstant_twoFamilyBudgets (β : ℝ) (hβ : 0 < β) :
    2 * (sosWitnessTorusRadiusConstant * historyLength β / historyBudget β) ≤
        sosMarkedWitnessConstant *
          (historyThinThreshold β + historyLength β / historyBudget β) ∧
      12 * (sosWitnessTorusRadiusConstant * historyRadius β ^ 2 / historyLength β) ≤
        sosMarkedWitnessConstant * historyRadius β ^ 2 / historyLength β := by
  have hB : 0 < historyBudget β := historyBudget_pos hβ
  have hL : 0 < historyLength β := by
    unfold historyLength
    have hpow : 0 < β ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hβ _
    exact_mod_cast (Nat.ceil_pos.mpr hpow)
  have hratio : 0 ≤ historyLength β / historyBudget β := div_nonneg hL.le hB.le
  have hthin : 0 ≤ historyThinThreshold β := by
    unfold historyThinThreshold
    exact Real.rpow_nonneg hβ.le _
  have hC := sosMarkedWitnessConstant_properties.2
  constructor
  · have hbase : 2 * (sosWitnessTorusRadiusConstant *
        (historyLength β / historyBudget β)) ≤
        sosMarkedWitnessConstant * (historyLength β / historyBudget β) := by
      calc
        2 * (sosWitnessTorusRadiusConstant *
            (historyLength β / historyBudget β)) ≤
            12 * (sosWitnessTorusRadiusConstant *
              (historyLength β / historyBudget β)) :=
          mul_le_mul_of_nonneg_right (by norm_num)
            (mul_nonneg sosWitnessTorusConstantProperties.1.le hratio)
        _ = (12 * sosWitnessTorusRadiusConstant) *
            (historyLength β / historyBudget β) := by ring
        _ ≤ sosMarkedWitnessConstant *
            (historyLength β / historyBudget β) :=
          mul_le_mul_of_nonneg_right hC hratio
    have hmul : sosWitnessTorusRadiusConstant * historyLength β /
        historyBudget β = sosWitnessTorusRadiusConstant *
          (historyLength β / historyBudget β) := by ring
    rw [hmul]
    calc
      2 * (sosWitnessTorusRadiusConstant *
          (historyLength β / historyBudget β)) ≤
          sosMarkedWitnessConstant * (historyLength β / historyBudget β) := hbase
      _ ≤ sosMarkedWitnessConstant * historyThinThreshold β +
          sosMarkedWitnessConstant * (historyLength β / historyBudget β) :=
        le_add_of_nonneg_left (mul_nonneg sosMarkedWitnessConstant_properties.1.le hthin)
      _ = sosMarkedWitnessConstant *
          (historyThinThreshold β + historyLength β / historyBudget β) := by ring
  · have hrhs : 0 ≤ historyRadius β ^ 2 / historyLength β :=
      div_nonneg (sq_nonneg _) hL.le
    have hscale : 12 * (sosWitnessTorusRadiusConstant *
        (historyRadius β ^ 2 / historyLength β)) ≤
        sosMarkedWitnessConstant * (historyRadius β ^ 2 / historyLength β) := by
      calc
        12 * (sosWitnessTorusRadiusConstant *
            (historyRadius β ^ 2 / historyLength β)) =
            (12 * sosWitnessTorusRadiusConstant) *
              (historyRadius β ^ 2 / historyLength β) := by ring
        _ ≤ sosMarkedWitnessConstant *
            (historyRadius β ^ 2 / historyLength β) :=
          mul_le_mul_of_nonneg_right hC hrhs
    have hdiv : sosWitnessTorusRadiusConstant * historyRadius β ^ 2 /
        historyLength β = sosWitnessTorusRadiusConstant *
          (historyRadius β ^ 2 / historyLength β) := by ring
    have hdivC : sosMarkedWitnessConstant * historyRadius β ^ 2 /
        historyLength β = sosMarkedWitnessConstant *
          (historyRadius β ^ 2 / historyLength β) := by ring
    rw [hdiv, hdivC]
    calc
      12 * (sosWitnessTorusRadiusConstant *
          (historyRadius β ^ 2 / historyLength β)) ≤
          sosMarkedWitnessConstant * (historyRadius β ^ 2 / historyLength β) := hscale

/-!
## `sosMarkedWitnessFamily` (`thm:history-rg-input#six-class-family`)

Lean statement, verbatim:

```lean
noncomputable def sosMarkedWitnessFamily (β : ℝ) (n Θ₁ Θ₂ : ℕ+) :
    Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
```

* Source scales `B,R,L` are the fixed `historyBudget`, `historyRadius`, and `historyLength`
  definitions; `historyThinThreshold β` is `δ^g_β=β^(-1/10)` (§4 [`sec:model-grassmann`]).
* The size threshold is the membership clause of `RG.markedWitnessFamily`, namely
  `historyBudget β ≤ W.card` (§4 [`sec:model-grassmann`]).
* The six-class representation, six fixed orientation/direction labels, remainder and exceptional
  orientation budgets are the existential `PeriodicSixUnionPresentation` in that family
  (§4 [`sec:model-grassmann`]).
* `sosMarkedWitnessConstant` is fixed before the pattern `W`; its twelve-fold budget dominates
  the source witness constant by `sosMarkedWitnessConstant_properties` (§4 [`sec:model-grassmann`]).
* Distinct patterns are counted once because the family is a `Set` of patterns and presentations
  are existential (§4 [`sec:model-grassmann`]).

The remaining statements in §4 [`sec:model-grassmann`] are the separate `family-properties` node; the
coefficient-containment part of that node needs the SOS mixed-envelope result.
-/

end TiltedIsing.Impl.Sos

end
