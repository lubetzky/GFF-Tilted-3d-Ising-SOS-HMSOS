-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryEntropy
public import TiltedIsing.Impl.Sos.HistoryScales

/-!
# The mixed-family entropy rate

The additional thin fraction in the proof of Proposition 3.12 [`prop:mixed-envelopes`] is β^(-1/10).
The other scales are the rounded powers already used by stack witnesses.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Filter Asymptotics Topology

/-- The extra thin-fraction contribution vanishes at the encoding scale,
the proof of Proposition 3.12 [`prop:mixed-envelopes`]. Its exact asymptotic power is β^(-9/100). -/
theorem thinFraction_encodingScale_tendsto :
    Tendsto (fun β : ℝ => β ^ (-(1 / 10 : ℝ)) * witnessEncodingScale β ^ 2)
      atTop (𝓝 0) := by
  apply tendsto_zero_of_equivalent_rpow (a := -(9 / 100)) _ (by norm_num)
  have hp : (fun β : ℝ => β ^ (-(1 / 10 : ℝ))) ~[atTop]
      (fun β : ℝ => β ^ (-(1 / 10 : ℝ))) := IsEquivalent.refl
  apply (hp.mul (witnessEncodingScale_equivalent.pow 2)).congr_right
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [← Real.rpow_mul_natCast hβ.le, ← Real.rpow_add hβ]
  norm_num

/-- Eq. (3.14) [`eq:entropy-rate-vanishing`], for the displayed
δβ = β^(-1/10) + CLβ/Bβ and l = floor(sqrt Rβ).
The fixed geometric constant is chosen before the β limit. -/
theorem entropyRate_vanishing_of_witnessScales (C : ℝ) :
    Tendsto (fun β : ℝ =>
      1 / witnessEncodingScale β ^ 2 + witnessEncodingScale β / witnessRadius β +
        (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β) *
          witnessEncodingScale β ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun β => witnessRadius β ^ 2 / witnessLength β) atTop (𝓝 0) := by
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := witnessScale_ratios
  refine ⟨?_, h₄⟩
  have hC := h₃.const_mul C
  have hδ := thinFraction_encodingScale_tendsto.add hC
  convert (by simpa only [mul_zero, add_zero] using (h₁.add h₂).add hδ) using 1
  congr 1
  funext β
  ring

/-- Eq. (3.14) [`eq:entropy-rate-vanishing`], using the history scales and the source's δβ = dβ + CLβ/Bβ. -/
theorem entropyRate_vanishing (C : ℝ) :
    Tendsto (fun β : ℝ =>
      1 / witnessEncodingScale β ^ 2 + witnessEncodingScale β / Sos.historyRadius β +
        (Sos.historyThinThreshold β + C * Sos.historyLength β / Sos.historyBudget β) *
          witnessEncodingScale β ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun β => Sos.historyRadius β ^ 2 / Sos.historyLength β) atTop (𝓝 0) := by
  simpa only [Sos.historyRadius, Sos.historyLength, Sos.historyThinThreshold,
    Sos.historyBudget, witnessRadius, witnessLength, witnessBudget, witnessPowerScale,
    Real.sqrt_eq_rpow] using entropyRate_vanishing_of_witnessScales C

end TiltedIsing.Impl.Lozenge

/-!
## `eq:entropy-rate-vanishing`

```lean
theorem entropyRate_vanishing (C : ℝ) :
    Tendsto (fun β : ℝ =>
      1 / witnessEncodingScale β ^ 2 + witnessEncodingScale β / Sos.historyRadius β +
        (Sos.historyThinThreshold β + C * Sos.historyLength β / Sos.historyBudget β) *
          witnessEncodingScale β ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun β => Sos.historyRadius β ^ 2 / Sos.historyLength β) atTop (𝓝 0)
```

* Fixed geometric constant: `C : ℝ`, before both limits.
* β→∞: the domain filters of both `Tendsto` clauses are `atTop`.
* History scales: `Sos.historyRadius`, `Sos.historyLength`,
  `Sos.historyBudget`, `Sos.historyThinThreshold`, from `HistoryScales`.
* l=floor(sqrt Rβ): `witnessEncodingScale`, definitionally the same Rβ.
* δβ=dβ+CLβ/Bβ: the parenthesized sum in the first limit.
* l^(-2)+l/Rβ+δβ l²→0: the first `Tendsto ... (𝓝 0)`.
* Rβ²/Lβ→0: the second conjunct.

-/
