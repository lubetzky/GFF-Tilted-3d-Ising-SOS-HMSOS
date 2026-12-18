-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalHmsosRootAverageNode
public import TiltedIsing.Impl.Transfer.PhysicalHmsosLawNode
public import TiltedIsing.Impl.Lozenge.GeometryScales

/-! # Statement for the limiting HMSOS displacement moments

This is the displacement part of Corollary 6.14 [`cor:history-joint-diagonal`],
§6.3.1 [`sec:hmsos-reconstruction`]. It uses the actual
physically rooted Gibbs weights, without a finite-volume moment hypothesis.
This module does not assert the statement.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge

noncomputable section

/-- Physical-root displacement in the common lift, §6.3.1 [`sec:hmsos-reconstruction`].
Both heights are evaluated before separately rooting the reference. -/
def hmsosPhysicalRootDisplacement {n Θ₁ Θ₂ : ℕ+}
    (H : PhysicalHmsosRoot n Θ₁ Θ₂) : ℤ :=
  H.1 (0, 0) - rootingT1Height H.1 (0, 0)

/-- The full physical-root displacement law, §6.3.1 [`sec:hmsos-reconstruction`]. This is a
sum over all physically rooted states with their actual Boltzmann weights;
no restriction on displacement relative to a transverse period is imposed. -/
def hmsosPhysicalRootDisplacementMeasure (β : ℝ) (n Θ₁ Θ₂ : ℕ+) : Measure ℤ :=
  (ENNReal.ofReal (physicalHmsosAtomPartition β n Θ₁ Θ₂))⁻¹ •
    Measure.sum (fun H : PhysicalHmsosRoot n Θ₁ Θ₂ =>
      ENNReal.ofReal (physicalHmsosAtomWeight β n Θ₁ Θ₂ H) •
        Measure.dirac (hmsosPhysicalRootDisplacement H))

/-- The displacement measure really is a probability law at positive
temperature; no normalization premise is needed in its statement. -/
theorem hmsosPhysicalRootDisplacementMeasure_probability
    (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+) :
    IsProbabilityMeasure (hmsosPhysicalRootDisplacementMeasure β n Θ₁ Θ₂) := by
  rw [isProbabilityMeasure_iff]
  simp only [hmsosPhysicalRootDisplacementMeasure, Measure.smul_apply,
    Measure.sum_apply _ MeasurableSet.univ, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  have hs : Summable (physicalHmsosAtomWeight β n Θ₁ Θ₂) :=
    (physicalHmsos_partition_finiteness β hβ n Θ₁ Θ₂).2
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun H => (show 0 ≤ physicalHmsosAtomWeight β n Θ₁ Θ₂ H from
      (Real.exp_pos _).le)) hs]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (physicalHmsosAtomPartition_pos β hβ n Θ₁ Θ₂)).ne'
    ENNReal.ofReal_ne_top

/-- Admissible physical windings tending to a positive slope: volume tends
to infinity and the two winding-to-period ratios tend to the prescribed
slopes (§6.3.1 [`sec:hmsos-reconstruction`]). Positivity of the slope is quantified in the
statement that uses this predicate. -/
def HmsosWindingsConverge (n Θ₁ Θ₂ : ℕ → ℕ+) (θ₁ θ₂ : ℝ) : Prop :=
  Tendsto (fun k => (n k : ℕ)) atTop atTop ∧
    Tendsto (fun k => ((Θ₁ k : ℕ) : ℝ) / (n k : ℕ)) atTop (𝓝 θ₁) ∧
    Tendsto (fun k => ((Θ₂ k : ℕ) : ℝ) / (n k : ℕ)) atTop (𝓝 θ₂)

/-- Tightness on the discrete integer displacement carrier, §6.3.1 [`sec:hmsos-reconstruction`]. Integer intervals exhaust all its finite subsets. -/
def HmsosDisplacementsTight (μ : ℕ → Measure ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ k : ℕ,
    μ k {r | (M : ℤ) < |r|} ≤ ENNReal.ofReal ε

/-- A subsequential displacement limit on the discrete carrier, §6.3.1 [`sec:hmsos-reconstruction`]. Convergence of all atom probabilities to a probability law
is the discrete form of convergence in distribution. -/
def HmsosDisplacementSubsequentialLimit (μ : ℕ → Measure ℤ)
    (ν : ProbabilityMeasure ℤ) : Prop :=
  ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ r : ℤ,
    Tendsto (fun k => μ (a k) {r}) atTop (𝓝 ((ν : Measure ℤ) {r}))

/-- The two estimates in Lemma 6.13 [`lem:lower-displacement-tails`], §6.3.1 [`sec:hmsos-reconstruction`], for a limiting probability law on integer displacements.
Integrability is explicit so the real integral cannot silently be zero
for a nonintegrable moment. `Cp` depends only on the moment order. -/
def HmsosLimitingDisplacementBounds (β : ℝ) (ν : ProbabilityMeasure ℤ)
    (C c c' : ℝ) (Cp : ℝ → ℝ) : Prop :=
  (∀ r : ℕ, 1 ≤ r →
    ((ν : Measure ℤ) {x | (r : ℤ) ≤ |x|}).toReal ≤
      C * Real.exp (-c * β * r) + C * Real.exp (-c * witnessBudget β * r)) ∧
  (∀ p : ℝ, 0 < p →
    Integrable (fun x : ℤ => |(x : ℝ)| ^ p) (ν : Measure ℤ) ∧
      (∫ x : ℤ, |(x : ℝ)| ^ p ∂(ν : Measure ℤ)) ≤
        Cp p * Real.exp (-c' * witnessBudget β))

/-- Statement: `cor:history-joint-diagonal#limiting-moments`,
§6.3.1 [`sec:hmsos-reconstruction`]. Every positive limiting physical
slope has a sufficiently low-temperature regime, uniform in approximating
windings. The physical displacements are tight and every subsequential
limit satisfies both source bounds, for all integer radii and positive
real moment orders. No finite-volume moment bound is asserted.

Constants precede temperature, windings, and limiting laws; slope
dependence follows the node's CONSTANT_SCOPE (the proof uses N₀/n²).
-/
def HmsosJointExponentialLimitingMomentsStatement : Prop :=
  ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
    ∃ β₀ C c c' : ℝ, ∃ Cp : ℝ → ℝ,
      0 < β₀ ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧
      (∀ p : ℝ, 0 < p → 0 < Cp p) ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ n Θ₁ Θ₂ : ℕ → ℕ+,
        HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
          HmsosDisplacementsTight
            (fun k => hmsosPhysicalRootDisplacementMeasure β (n k) (Θ₁ k) (Θ₂ k)) ∧
          ∀ ν : ProbabilityMeasure ℤ,
            HmsosDisplacementSubsequentialLimit
              (fun k => hmsosPhysicalRootDisplacementMeasure β (n k) (Θ₁ k) (Θ₂ k)) ν →
            HmsosLimitingDisplacementBounds β ν C c c' Cp

/-- The exact limiting-moments bounds include an integrable squared
displacement, the moment input used at §6.3.2 [`sec:physical-local-limit`]; §6.1 [`sec:quantitative-coordinate-change`]. -/
theorem hmsosPhysicalLocalLimit_integrable_sq_of_limitingBounds
    {β C c c' : ℝ} {Cp : ℝ → ℝ} {ν : ProbabilityMeasure ℤ}
    (h : HmsosLimitingDisplacementBounds β ν C c c' Cp) :
    Integrable (fun x : ℤ => (x : ℝ) ^ (2 : ℕ)) (ν : Measure ℤ) := by
  have hp := (h.2 2 (by norm_num)).1
  simpa only [Real.rpow_two, sq_abs] using hp

/-- Conditional on exactly the source limiting-moments statement, every
subsequential physical-root displacement limit in its low-temperature
regime has an integrable square. This is a helper, not the physical-limit
or physical-GFF node (§6.3.2 [`sec:physical-local-limit`]; §6.1 [`sec:quantitative-coordinate-change`]). -/
theorem hmsosPhysicalLocalLimit_integrable_sq_of_limitingMoments
    (h : HmsosJointExponentialLimitingMomentsStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
        ∀ ν : ProbabilityMeasure ℤ,
          HmsosDisplacementSubsequentialLimit
            (fun k => hmsosPhysicalRootDisplacementMeasure β (n k) (Θ₁ k) (Θ₂ k)) ν →
          Integrable (fun x : ℤ => (x : ℝ) ^ (2 : ℕ)) (ν : Measure ℤ) := by
  obtain ⟨β₀, C, c, c', Cp, hβ₀, _, _, _, _, hb⟩ := h θ₁ θ₂ hθ₁ hθ₂
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ hw ν hν
  exact hmsosPhysicalLocalLimit_integrable_sq_of_limitingBounds
    ((hb β hβ n Θ₁ Θ₂ hw).2 ν hν)

/-! ## Statement — limiting moments

Lean statement, verbatim:

```lean
def HmsosJointExponentialLimitingMomentsStatement : Prop :=
  ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
    ∃ β₀ C c c' : ℝ, ∃ Cp : ℝ → ℝ,
      0 < β₀ ∧ 0 < C ∧ 0 < c ∧ 0 < c' ∧
      (∀ p : ℝ, 0 < p → 0 < Cp p) ∧
      ∀ β : ℝ, β₀ ≤ β → ∀ n Θ₁ Θ₂ : ℕ → ℕ+,
        HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
          HmsosDisplacementsTight
            (fun k => hmsosPhysicalRootDisplacementMeasure β (n k) (Θ₁ k) (Θ₂ k)) ∧
          ∀ ν : ProbabilityMeasure ℤ,
            HmsosDisplacementSubsequentialLimit
              (fun k => hmsosPhysicalRootDisplacementMeasure β (n k) (Θ₁ k) (Θ₂ k)) ν →
            HmsosLimitingDisplacementBounds β ν C c c' Cp
```

* Positive limiting physical slopes: `∀ θ₁ θ₂`, followed by their positivity.
* Sufficiently large β: `∃ β₀`, then `∀ β, β₀ ≤ β`.
* Constants uniform in temperature, windings, and subsequential limits:
  `C c c' Cp` are selected before those data; `Cp` is a function of `p`.
* Every approximating winding sequence: `∀ n Θ₁ Θ₂`, with precisely
  `HmsosWindingsConverge`; its three conjuncts give diverging volume and
  the two limiting winding ratios.
* Actual physical-root displacement: the measure is the normalized
  Boltzmann sum over `PhysicalHmsosRoot`; its atom is `H(0) − T₁H(0)`.
* Tightness: `HmsosDisplacementsTight` in the first conclusion.
* Every subsequential limit: `∀ ν` with the discrete subsequential-limit
  predicate; `ν` is a probability measure on the whole integer carrier.
* Every integer r ≥ 1 and the two exponentials: first conjunct of
  `HmsosLimitingDisplacementBounds`, with the `witnessBudget β`.
* Every real p > 0 and its moment bound: second conjunct, including
  integrability and the source's `Cp p * exp (-c' * Bβ)`.
* No finite-volume moment assertion: none occurs in this Prop.

 The last theorem is a
conditional helper extracting its squared-moment clause.

## Conditional helper — the exact Prop supplies the square moment

Lean statement, verbatim:

```lean
theorem hmsosPhysicalLocalLimit_integrable_sq_of_limitingMoments
    (h : HmsosJointExponentialLimitingMomentsStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
        ∀ ν : ProbabilityMeasure ℤ,
          HmsosDisplacementSubsequentialLimit
            (fun k => hmsosPhysicalRootDisplacementMeasure β (n k) (Θ₁ k) (Θ₂ k)) ν →
          Integrable (fun x : ℤ => (x : ℝ) ^ (2 : ℕ)) (ν : Measure ℤ)
```

* Additional dependency: `h` is exactly the limiting-moments statement.
* Positive slopes, large β, and approximating windings: the displayed
  quantifiers preserve the statement's order and its common threshold.
* Every subsequential displacement limit: `∀ ν` and the following premise.
* Required square moment: the concluding integrability; obtained by
  taking `p = 2` in the exact dependency, without a new decoder premise.
* This does not assert stationarity, ergodicity, or construction of the
  physical coupling; those are separate conclusions of the parent node.
-/

end
end TiltedIsing.Impl.Transfer

end
