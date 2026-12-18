-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedThinExtraction

/-!
# The source thin exponent at the history scales

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]: Bβ ≤ 2√β, dβ=β^(-1/10), and the exponentially
small budget correction is eventually at most β^(2/5)/16.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section

theorem historyBudget_le_two_sqrt {β : ℝ} (hβ : 1 ≤ β) :
    historyBudget β ≤ 2 * Real.sqrt β := by
  have hs : 1 ≤ Real.sqrt β := Real.one_le_sqrt.mpr hβ
  have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg β)
  change (⌈Real.sqrt β⌉₊ : ℝ) ≤ 2 * Real.sqrt β
  linarith

theorem thin_history_payment {β : ℝ} (hβ : 1 ≤ β) :
    β ^ (2 / 5 : ℝ) / 8 ≤ β * historyThinThreshold β / (4 * historyBudget β) := by
  have hb : 0 < β := lt_of_lt_of_le (by norm_num) hβ
  have hB : 0 < historyBudget β := by
    unfold historyBudget
    exact_mod_cast Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hb)
  have he : β * historyThinThreshold β = β ^ (2 / 5 : ℝ) * Real.sqrt β := by
    unfold historyThinThreshold
    rw [Real.sqrt_eq_rpow]
    calc
      β * β ^ (-(1 / 10 : ℝ)) = β ^ (1 : ℝ) * β ^ (-(1 / 10 : ℝ)) := by rw [Real.rpow_one]
      _ = β ^ ((1 : ℝ) - 1 / 10) := by rw [← Real.rpow_add hb]; congr 1
      _ = β ^ (2 / 5 : ℝ) * β ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hb]; congr 1; ring
  rw [he]
  apply (le_div_iff₀ (by positivity : 0 < 4 * historyBudget β)).mpr
  have hp := mul_le_mul_of_nonneg_left (historyBudget_le_two_sqrt hβ)
    (Real.rpow_nonneg hb.le (2 / 5 : ℝ))
  nlinarith

/-- `prop:mixed-envelopes#thin-estimate`, the proof of Proposition 3.12 [`prop:mixed-envelopes`].
The decay constant and the temperature threshold are absolute. -/
theorem mixedEnvelopes_thinEstimate :
    ∃ c β₀ : ℝ, 0 < c ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (φ : PlanarFootprintReference) (hR : 2 ≤ historyRadius β)
        (P : Finset (HexVertex × HexVertex)), (P : Set _) ⊆ φ.tiling →
      mixedThinCoefficient φ β hR P ≤
        ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) := by
  obtain ⟨C,β₁,hC,hbound⟩ := mixedThinCoefficient_source_exponent
  have hlin : Tendsto (fun β : ℝ => β / 128) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hlim : Tendsto (fun β : ℝ => C * Real.exp (-(β / 128))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul C
  have hev : ∀ᶠ β : ℝ in atTop, C * Real.exp (-β / 128) < 1 / 16 := by
    have hh := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
    simpa only [mul_zero,neg_div] using hh
  obtain ⟨β₂,hβ₂⟩ := (eventually_atTop.1 hev)
  refine ⟨1 / 16,max (max β₁ β₂) 1,by norm_num,?_⟩
  intro β hβ φ hR P hP
  have hb1 : β₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hb2 : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hb : 1 ≤ β := (le_max_right _ _).trans hβ
  apply (hbound β hb1 φ hR P hP).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hpay := thin_history_payment hb
  have hp : 1 ≤ β ^ (2 / 5 : ℝ) := Real.one_le_rpow hb (by norm_num)
  have he := hβ₂ β hb2
  have hs : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hcoef : -β * historyThinThreshold β / (4 * historyBudget β) +
      C * Real.exp (-β / 128) ≤ -(1 / 16) * β ^ (2 / 5 : ℝ) := by
    have hn : -β * historyThinThreshold β / (4 * historyBudget β) =
        -(β * historyThinThreshold β / (4 * historyBudget β)) := by ring
    rw [hn]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hcoef hs]

end
end TiltedIsing.Impl.Lozenge

/-!
## `prop:mixed-envelopes#thin-estimate`

```lean
theorem mixedEnvelopes_thinEstimate :
    ∃ c β₀ : ℝ, 0 < c ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (φ : PlanarFootprintReference) (hR : 2 ≤ historyRadius β)
        (P : Finset (HexVertex × HexVertex)), (P : Set _) ⊆ φ.tiling →
      mixedThinCoefficient φ β hR P ≤
        ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card))
```

* Absolute decay constant and temperature threshold: `∃ c β₀`, `0 < c`, before every β, reference and pattern.
* Sufficiently large β: `β₀ ≤ β`.
* Pattern in a monotone reference tiling: `φ`, `P`, and `(P : Set _) ⊆ φ.tiling`; the proof also covers disconnected P.
* Source history scales: `hR`, `historyBudget`, and `historyThinThreshold` used in the actual coefficient definition.
* Thin part sums exactly the source allocation with multiplicity: `mixedThinCoefficient` uses `mixedGoodMass` and the cutoff `dβ * P.card ≤ q(F)`.
* Source conclusion: the displayed bound with exponent `-c * β^(2/5) * P.card`.
* Minimum excess, the extracted exponential, W=P containment, the actual reference-budget-set count, and the asymptotic simplification are all discharged in the imported proof chain.
* The proof provides `c = 1/16`; the statement retains the source existential quantifier.
-/
