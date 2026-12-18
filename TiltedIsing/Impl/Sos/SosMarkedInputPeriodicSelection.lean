-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ArbitraryMarkedEnvelope
public import TiltedIsing.Impl.Sos.SosMarkedInputFamilyNode

/-! # Marked estimates for pattern-dependent periodic SOS references

The periodic branch of the canonical rule (§4.2 [`sec:sos-canonical`]) chooses a reference
separately for each extendable pattern and assigns zero to absent patterns. This
module transfers the actual coefficient bounds through precisely that selection
operation. It does not identify the planar branch of the canonical rule.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
  TiltedIsing.Impl.RG
open Filter Topology
open scoped Classical
noncomputable section

attribute [local instance] Classical.propDecidable
local instance selectedMarkedTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- An actual periodic SOS reference with the scales at which its enlarged
coefficients are evaluated (§3.2.5 [`sec:sos-mixed-coefficients`]; §4.2 [`sec:sos-canonical`]). -/
structure SosPeriodicCoefficientReference (n Θ₁ Θ₂ : ℕ+) (β : ℝ) where
  surface : PeriodicTorusSurface n Θ₁ Θ₂
  monotone : IsMonotoneSurface surface.1
  scales : SosEnlargedCoefficientScales n Θ₁ Θ₂ β

/-- Thin and fat parts selected pattern by pattern. `none` implements the source
zero branch for an absent periodic extension (§4.2 [`sec:sos-canonical`]). -/
def sosSelectedPeriodicParts {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (r : Option (SosPeriodicCoefficientReference n Θ₁ Θ₂ β))
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : ENNReal × ENNReal :=
  match r with
  | none => (0, 0)
  | some r =>
    (sosEnlargedThinCoefficient (φ := r.surface) (hφ := r.monotone) r.scales P,
      sosEnlargedFatCoefficient (φ := r.surface) (hφ := r.monotone) r.scales P)

/-- Uniform estimates survive arbitrary, pattern-dependent choices of periodic
reference, including the source zero branch. No common reference is required.
The final assertion is the actual six-class containment, not a numerical model
of the coefficients (§4 [`sec:model-grassmann`]). -/
theorem sosSelectedPeriodicParts_bounds :
    ∃ (C β₀ : ℝ), 0 < C ∧ ∀ᶠ β : ℝ in atTop,
      β₀ ≤ β ∧ ∀ (n Θ₁ Θ₂ : ℕ+)
        (r : Finset (PeriodicTile n Θ₁ Θ₂) →
          Option (SosPeriodicCoefficientReference n Θ₁ Θ₂ β))
        (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      (sosSelectedPeriodicParts (r P) P).1 ≤
        ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * β ^ (2 / 5 : ℝ) * P.card)) ∧
      (sosSelectedPeriodicParts (r P) P).2 ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
      ((sosSelectedPeriodicParts (r P) P).2 ≠ 0 →
        periodicTilePattern n Θ₁ Θ₂ P ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂) := by
  obtain ⟨C, β₁, hC, hf⟩ := sosEnlargedCoefficient_uniformBudget
  obtain ⟨β₂, ht⟩ := sosMixedEnvelopes_thinEnvelope_bound
  refine ⟨C, max β₁ β₂, hC, ?_⟩
  filter_upwards [sosMarkedInput_fatContainment, eventually_ge_atTop (max β₁ β₂)]
    with β hg hβ
  refine ⟨hβ, ?_⟩
  intro n Θ₁ Θ₂ r P
  cases hr : r P with
  | none => simp [sosSelectedPeriodicParts]
  | some R =>
    exact ⟨ht β ((le_max_right _ _).trans hβ) n Θ₁ Θ₂
        R.surface R.monotone R.scales P,
      (hf β ((le_max_left _ _).trans hβ) n Θ₁ Θ₂
        R.surface R.monotone R.scales P).2,
      hg n Θ₁ Θ₂ R.surface R.monotone R.scales P⟩

/-- All marked estimates for the periodic selection branch, uniformly over the
reference selection, the insertion's containing references, roots and thresholds.
Both recovery equalities retain the exact already-summed history coefficients.
This helper supplies the periodic part of §4 [`sec:model-grassmann`]; the planar canonical
comparison is a separate obligation. -/
theorem sosMarkedInput_selectedPeriodicEnvelopes :
    ∃ (c : ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ (n Θ₁ Θ₂ : ℕ+), n₀ ≤ (n : ℕ) →
      ∀ (r : Finset (PeriodicTile n Θ₁ Θ₂) →
          Option (SosPeriodicCoefficientReference n Θ₁ Θ₂ β))
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
      (∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
        (((sosSelectedPeriodicParts (r P) P).1).toNNReal : ENNReal) =
          (sosSelectedPeriodicParts (r P) P).1 ∧
        (((sosSelectedPeriodicParts (r P) P).2).toNNReal : ENNReal) =
          (sosSelectedPeriodicParts (r P) P).2) ∧
      ArbitraryMarkedEnvelopeConclusion sosMarkedWitnessConstant β c (ε β) ρ root s
        (fun P => (sosSelectedPeriodicParts (r P) P).1.toNNReal)
        (fun P => (sosSelectedPeriodicParts (r P) P).2.toNNReal) := by
  obtain ⟨C, β₀, hC, hb⟩ := sosSelectedPeriodicParts_bounds
  let e₀ := fun β : ℝ => C * Real.exp (-β / 64)
  have he₀ : Tendsto e₀ atTop (𝓝 0) := by
    simpa only [e₀, neg_div, mul_zero, Function.comp_def, id_eq] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 64))).const_mul C
  obtain ⟨η, ε, hη, hε, hm⟩ := markedUnionEnvelopes_arbitrary
    sosMarkedWitnessConstant (1 / 4 : ℝ)
    sosMarkedWitnessConstant_properties.1.le (by norm_num) e₀ he₀
  refine ⟨1 / 16, ε, by norm_num, hε, ?_⟩
  filter_upwards [hm, hb, sosMarkedInput_periodicUnionScales 1 η (by norm_num) hη]
    with β hm hb hs
  obtain ⟨n₀, hn₀⟩ := hs
  refine ⟨n₀, ?_⟩
  intro n Θ₁ Θ₂ hn r ρ root s
  have ht P := (hb.2 n Θ₁ Θ₂ r P).1
  have hf P := (hb.2 n Θ₁ Θ₂ r P).2.1
  have htf P : (sosSelectedPeriodicParts (r P) P).1 ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (ht P) ENNReal.ofReal_lt_top)
  have hff P : (sosSelectedPeriodicParts (r P) P).2 ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (hf P) ENNReal.ofReal_lt_top)
  refine ⟨fun P => ⟨ENNReal.coe_toNNReal (htf P), ENNReal.coe_toNNReal (hff P)⟩, ?_⟩
  have h := hm n Θ₁ Θ₂ ρ root s
    (fun P => (sosSelectedPeriodicParts (r P) P).1.toNNReal)
    (fun P => (sosSelectedPeriodicParts (r P) P).2.toNNReal)
    (hn₀ n Θ₁ Θ₂ hn).2.2
  rw [show ((1 / 4 : ℝ) / 4) = 1 / 16 by norm_num] at h
  apply h
  constructor
  · intro P _
    change (sosSelectedPeriodicParts (r P) P).1.toReal ≤ _
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), mul_assoc, neg_mul] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht P)
  · intro P _
    change (sosSelectedPeriodicParts (r P) P).2.toReal ≤ _
    simpa only [ENNReal.toReal_ofReal (Real.exp_nonneg _), e₀, mul_assoc] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hf P)
  · intro P _ hne
    apply (hb.2 n Θ₁ Θ₂ r P).2.2
    intro he
    exact hne (by rw [he]; rfl)

end
end TiltedIsing.Impl.Sos
end

/-!
## Continuation helpers

Lean statement, verbatim:

```lean
theorem sosSelectedPeriodicParts_bounds:
 ∃ (C β₀ : ℝ), 0 < C ∧ ∀ᶠ β : ℝ in atTop,
 β₀ ≤ β ∧ ∀ (n Θ₁ Θ₂ : ℕ+)
 (r: Finset (PeriodicTile n Θ₁ Θ₂) →
 Option (SosPeriodicCoefficientReference n Θ₁ Θ₂ β))
 (P: Finset (PeriodicTile n Θ₁ Θ₂)),
 (sosSelectedPeriodicParts (r P) P).1 ≤
 ENNReal.ofReal (Real.exp (-(1 / 4 : ℝ) * β ^ (2 / 5 : ℝ) * P.card)) ∧
 (sosSelectedPeriodicParts (r P) P).2 ≤
 ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
 ((sosSelectedPeriodicParts (r P) P).2 ≠ 0 →
 periodicTilePattern n Θ₁ Θ₂ P ∈ sosMarkedWitnessFamily β n Θ₁ Θ₂)
```

Lean statement, verbatim:

```lean
theorem sosMarkedInput_selectedPeriodicEnvelopes:
 ∃ (c: ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ (n Θ₁ Θ₂ : ℕ+), n₀ ≤ (n: ℕ) →
 ∀ (r: Finset (PeriodicTile n Θ₁ Θ₂) →
 Option (SosPeriodicCoefficientReference n Θ₁ Θ₂ β))
 (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
 (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ),
 (∀ P: Finset (PeriodicTile n Θ₁ Θ₂),
 (((sosSelectedPeriodicParts (r P) P).1).toNNReal: ENNReal) =
 (sosSelectedPeriodicParts (r P) P).1 ∧
 (((sosSelectedPeriodicParts (r P) P).2).toNNReal: ENNReal) =
 (sosSelectedPeriodicParts (r P) P).2) ∧
 ArbitraryMarkedEnvelopeConclusion sosMarkedWitnessConstant β c (ε β) ρ root s
 (fun P => (sosSelectedPeriodicParts (r P) P).1.toNNReal)
 (fun P => (sosSelectedPeriodicParts (r P) P).2.toNNReal)
```

* Source coefficient input, §4.2 [`sec:sos-canonical`]: `r` selects an actual periodic SOS reference separately for every pattern, or the zero branch. `sosSelectedPeriodicParts` evaluates the actual already-summed thin/fat coefficients.
* Uniform constants: `C`, `c`, the temperature threshold and the error function precede every reference selection, quotient, root and size threshold.
* Large-volume regime, : `n₀` is chosen after β and before the period data; the periodic-union checks include both encoding-scale inequalities and the systole inequality.
* Thin/fat numerical clauses, §4 [`sec:model-grassmann`]: `ArbitraryMarkedEnvelopeConclusion` contains the literal marked allocation, exact split, nonnegativity, thin exponential decay, complementary exponential bound and support vanishing below `max(s,B)`.
* Fat unions, §4 [`sec:model-grassmann`]: the same conclusion contains the rooted entropy and fatness bounds for the merged supports, including noncontractible supports.
* Exact weights: the two recovery equalities identify the NNReal envelopes with the ENNReal history sums; their finiteness is derived from the proved envelopes.
* Scope: these are periodic-selection helpers. They do not define the canonical planar branch or claim the canonical the proof of Theorem 4.7 [`thm:history-rg-input`] node.

-/
