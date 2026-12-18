-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetAxisTwoEnergy
public import TiltedIsing.Impl.Sos.StackCoverIncidence
public import TiltedIsing.Impl.Sos.StackCoverExcess

/-! # Third-stage quantitative input for mixed stack envelopes

The two-square neighborhood construction in `prop:interface-mixed-envelopes` assigns at most
`75 |D|` pieces to a vertical defect with support `D` (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]). This module supplies its
energy conversion: the direction-two support-energy inequality and the exact frozen-energy
identity imply that this piece count is bounded by `38` times the defect excess. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- A direction-two defect pays at least two excess units per supported column. This is the
`E₃(δ) ≥ 2 |D_δ|` input in the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]. -/
theorem interfacePerturbedMixedEnvelopes_verticalDefectSupportEnergy
    {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 φ) :
    2 * d.support.ncard ≤ axisTorusDefectExcess d := by
  have hsupport := axisTorusDefect_quotientSupportEnergy d
  have hquotient : (axisDefectQuotientExcess d : ℝ) =
      (axisTorusDefectExcess d : ℝ) := by
    rw [interfaceAxisTwoDefectQuotientExcess_eq_isingEnergy_sub,
      axisTorusDefectExcess_eq]
  have hreal : (2 * (d.support.ncard : ℝ)) ≤
      (axisDefectQuotientExcess d : ℝ) := by
    exact_mod_cast hsupport
  rw [hquotient] at hreal
  exact_mod_cast hreal

/-- The `75 |D|` neighborhood pieces assigned to a vertical defect are bounded by `38` times
its excess. The factor `38` is the integer rounding of `75/2` and is uniform over periods and
reference interfaces (the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]). -/
theorem interfacePerturbedMixedEnvelopes_verticalDefectPieceBound
    {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 φ) :
    75 * d.support.ncard ≤ 38 * axisTorusDefectExcess d := by
  have h := interfacePerturbedMixedEnvelopes_verticalDefectSupportEnergy d
  omega

/-- Summing the third-stage piece bound over any finite family of vertical defects preserves the
same uniform constant. The componentwise sum is the third-stage contribution used in the mixed
cover count in the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`]. -/
theorem interfacePerturbedMixedEnvelopes_verticalFamilyPieceBound
    {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 φ)) :
    (∑ d ∈ D, 75 * d.support.ncard) ≤
      38 * ∑ d ∈ D, axisTorusDefectExcess d := by
  calc
    (∑ d ∈ D, 75 * d.support.ncard) ≤
        ∑ d ∈ D, 38 * axisTorusDefectExcess d := by
          apply Finset.sum_le_sum
          intro d hd
          exact interfacePerturbedMixedEnvelopes_verticalDefectPieceBound d
    _ = 38 * ∑ d ∈ D, axisTorusDefectExcess d := by rw [← Finset.mul_sum]

end TiltedIsing.Impl.Interface
end

/-!
## Mixed-envelope third-stage inputs

### `interfacePerturbedMixedEnvelopes_verticalDefectSupportEnergy`

```lean
theorem interfacePerturbedMixedEnvelopes_verticalDefectSupportEnergy
    {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 2 φ) :
    2 * d.support.ncard ≤ axisTorusDefectExcess d
```

- Direction-two defect and support: `d` and `d.support` are the third-stage defect `δ` and its support `D_δ`.
- Excess: `axisTorusDefectExcess d` is `E₃(δ)`.
- Conclusion: `2 |D_δ| ≤ E₃(δ)`, from the quotient support-energy inequality and the exact axis-two frozen-energy identity.
- Source: the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`].

### `interfacePerturbedMixedEnvelopes_verticalFamilyPieceBound`

```lean
theorem interfacePerturbedMixedEnvelopes_verticalFamilyPieceBound
    {n Θ₁ Θ₂ : ℕ+} {φ : Cube → Bool}
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 φ)) :
    (∑ d ∈ D, 75 * d.support.ncard) ≤
      38 * ∑ d ∈ D, axisTorusDefectExcess d
```

- Defect family: `D` is any finite family of actual third-stage defects.
- Piece count: `75 |D_δ|` packages the at most 25 singleton tiles and 50 straight-row pieces per support point.
- Conclusion: their total is at most `38` times the summed third-stage excess.
- Source: the proof of Proposition 3.26 [`prop:interface-mixed-envelopes`].

These declarations prove only the quantitative third-stage input. The combined lower/vertical
cover, multiplicity-75 bound, injective row lifting, and transfer of the SOS witness family still
require a history-level incidence construction.
-/
