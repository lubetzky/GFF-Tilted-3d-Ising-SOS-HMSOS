-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryLiftLocalization

/-! # Uniform smallness and additive scale margins

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The smallness constant depends
only on the compact positive slope lower bound. An arbitrary fixed
additive margin, including the source beta scales, changes only the
admissible size threshold.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- One uniform smallness constant absorbs every fixed additive copying
or tube margin by increasing only the admissible torus size threshold. -/
theorem planarHistory_smallness_scales (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ M : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ+,
      n₀ ≤ (n : ℕ) → ∀ D : ℝ, D ≤ η * (n : ℝ) →
        30 * D + M < c * (n : ℝ) ∧ 6 * (D + 2) < (n : ℝ) := by
  refine ⟨c / 120, by positivity, ?_⟩
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (|M| + 100) / c)
  refine ⟨N, ?_⟩
  intro n hn D hD
  have hN' : 2 * (|M| + 100) < c * (N : ℝ) := by
    have hh := (div_lt_iff₀ hc).mp hN
    nlinarith
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlarge : 2 * (|M| + 100) < c * (n : ℝ) :=
    hN'.trans_le (mul_le_mul_of_nonneg_left hNn hc.le)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hcn : c * (n : ℝ) ≤ (n : ℝ) := by nlinarith
  constructor
  · nlinarith [le_abs_self M, abs_nonneg M]
  · nlinarith [abs_nonneg M]

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistorySmallnessScales

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_smallness_scales`

```lean
theorem planarHistory_smallness_scales (c: ℝ) (hc: 0 < c) (hc1 : c ≤ 1):
 ∃ η : ℝ, 0 < η ∧ ∀ M: ℝ, ∃ n₀ : ℕ, ∀ n: ℕ+,
 n₀ ≤ (n: ℕ) → ∀ D: ℝ, D ≤ η * (n: ℝ) →
 30 * D + M < c * (n: ℝ) ∧ 6 * (D + 2) < (n: ℝ)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
