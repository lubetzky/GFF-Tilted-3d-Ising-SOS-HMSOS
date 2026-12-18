-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass

/-! # On a shared valid sampler

Statement for the marked comparison of source trees, Lemma 5.32 [`lem:marked-source-comparison`]. Fix the
chart, the primitive constants and the sampler before selecting reserves.
The common estimates are on the independent prescribed expansions; the
production identifications are through `ofExpansion`. The source-relative
symbol identity used at a tested radius is `sourceStepCert_of_valid`.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A query at the chosen positive order. Unit insertion reads are
available at every birth shell through the observation shell, including zero. -/
def Item5Observation.atOrder (m j : ℕ) : Item5Observation → Prop
  | .scalar e | .remainder e _ _ _ => e.2.length + 1 = m
  | .bilinear _ _ _ => m = 1
  | .unit k _ _ _ _ _ => m = 1 ∧ k ≤ j

/-- The signed coefficients give the comparison on every common degree,
range and complete centered-row cutoff. -/
def Item5PrescribedExpansion.FiniteReconstruction {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (m j : ℕ) : Prop :=
  ∀ (F : Item5Cutoff) (o : Item5Observation), o.atOrder m j →
    let A := Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o
    (∑ i ∈ A.supportedWindow F, A.coefficient i.val) =
      Item5Observation.finite Y.toPrimitive F.1 F.2 j o -
        Item5Observation.finite X.toPrimitive F.1 F.2 j o

/-- Outgoing validity identifies the selected sampler columns with the
fixed finite trim, giving the signed reconstruction at every positive order. -/
theorem Item5PrescribedExpansion.finiteReconstruction_of_valid {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1))
    (m j : ℕ) : X.FiniteReconstruction Y m j :=
  fun F o _ => Item5Observation.sum_addressChronological X.toPrimitive Y.toPrimitive hValid j o F

/-- The signed chronological coefficients on the common supported
addresses sum to the difference of the corresponding production reads. -/
def Item5PrescribedExpansion.MarkedHasSum {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) (m j : ℕ) : Prop :=
  ∀ o : Item5Observation, o.atOrder m j →
    let A := Item5Observation.addressChronological X.toPrimitive Y.toPrimitive j o
    HasSum (fun i : A.Supported => A.coefficient i.val)
      (Item5Observation.production Y.toPrimitive j o - Item5Observation.production X.toPrimitive j o)

/-- The sampler-general two-path source comparison.

The independent prefix and difference budgets are at the wide weights.
Choose the positive connecting reserve and the smallness threshold
before the order. At that order choose the constant before the two
expansions, activities, depth and cutoffs. The factor `2^(5/2)` in the
degree reserve and the square root of two in the spatial rate enlarge
both outgoing bounds, paying for the manuscript scale before summing
degrees. Internal initial links use the endpoint's birth scale. The
reserve accounts for the comparison of its minimum tree with the
joined spatial length used for ordinary endpoints.
The unit entry uses the carry-subtracted bilinear with its fixed outgoing
reference divisor and has the additional quarter-power memory. -/
def KernelChart.Item5Conclusion (D : KernelChart)
    (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ) : Prop :=
  0 < c₁ → 0 < cΓ → 1 ≤ M → 0 < κ₀ → 0 < ℓ → ℓ ≤ 1 / 192 →
  0 < ρ → 0 < Cend → 0 ≤ Cz → 0 < Cs →
  ∃ κ κWide b bWide δ₀ η₀ τ : ℝ,
    0 < κ ∧ Real.sqrt 2 * κ ≤ κWide ∧ κWide ≤ κ₀ ∧
    0 < τ ∧ 12 * (Real.sqrt 2 * κ + τ) ≤ κWide ∧
    1 ≤ b ∧ 2 * b ≤ bWide ∧ (2 : ℝ) ^ (5 / 2 : ℝ) * b ≤ bWide ∧
    0 < δ₀ ∧ max δ₀ (Cz * δ₀ ^ 2) ≤ min (1 / 96) (1 - (2 : ℝ) ^ (-(2 * ℓ))) ∧
    0 < η₀ ∧
    ∀ m : ℕ, 0 < m → ∃ Cₘ : ℝ, 0 < Cₘ ∧
      ∀ (X Y : Item5PrescribedExpansion D) (δ η : ℝ) (j : ℕ) (aIn : ℝ) (a : ℕ → ℝ),
        0 ≤ δ → δ ≤ δ₀ → 0 ≤ η → η ≤ η₀ →
        X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
        Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η j →
        X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a j →
        let κOut := Real.sqrt 2 * κ
        let bOut := (2 : ℝ) ^ (5 / 2 : ℝ) * b
        X.WeightedMarkedBounds Y κOut κWide bOut bWide τ Cₘ η m j aIn a ∧
        X.FiniteReconstruction Y m j ∧
        X.MarkedHasSum Y m j ∧
        X.ObservationBounds Y κOut bOut Cₘ η m j aIn a

/-- The two expansions share the chart sampler, which is valid on
every outgoing shell used by the fixed trims. -/
def KernelChart.Item5 (D : KernelChart)
    (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ) : Prop :=
  (∀ j, D.sampler.Valid D.shell (j + 1)) →
    D.Item5Conclusion c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs

/-- An chart satisfies the common sampler hypothesis. -/
theorem KernelChart.item5_f54_of_item5 (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hD : D.shell = A.shell)
    (c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs : ℝ) (h : D.Item5 c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs) :
    D.Item5Conclusion c₁ cΓ M κ₀ ℓ ρ Cend Cz Cs :=
  h (D.sourceSamplerValid_of_f54 A hS hD)

end TiltedIsing.Impl.RG.Packet3
