-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGate

/-! # Prescribed-history reference localization comparison in canonical quartic units -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG

/-- Statement for the prescribed-prefix comparison in Lemma 5.23 [`lem:reference-localization-comparison`].
The physical Taylor recursion uses `t = Δ * u'`. Dividing the raw outgoing quartic
by `Δ` gives canonical units for comparison with the printed history `w = 4 * u'`.
The uniform radius and constant precede the chart and the depth. Each side uses its own
outgoing ratio, and the next prescribed quartic enters with the next step. -/
def ReferenceLocalizationComparisonV2 (charts : Set AdaptedInfraredCutoffData) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ r < 8 ∧ 0 < C ∧
    ∀ (D : AdaptedInfraredCutoffData), D ∈ charts →
      ∀ (J : ℕ) (u : Fin (J + 1) → ℝ) (η : ℝ), 0 ≤ η → η ≤ r →
        (∀ k, |u k| ≤ η) →
        let u' := criticalExtendPrefix u
        let Δ := |D.A.toLinearEquiv.toLinearMap.det|
        let t : ℕ → ℝ := fun k => Δ * u' k
        let v := 4 * u 0
        let a := Real.log (1 - v / 32)
        let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
        0 < 1 - v / 32 ∧ ρ 0 = 0 ∧
        (∀ k ≤ J + 1, 1 + ρ k ≠ 0) ∧
        ∃ (V : (k : ℕ) → Action k) (ell z : ℕ → ℝ),
          PrintedPrescribedPrefix a u' J V ell z ∧
          ∀ j ≤ J,
            |ρ (j + 1) - z (j + 1)| ≤ C * η * (2 : ℝ) ^ (-(j : ℝ) / 2) ∧
            |((canonicalReferenceRawQuartic D t ρ j).re / Δ / (1 + ρ (j + 1)) ^ 2 - u' j) -
              (ell (j + 1) / (1 + z (j + 1)) ^ 2 - 4 * u' j) / 4| ≤
              C * η ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2)

end TiltedIsing.Impl.Reference.GMT17Printed
