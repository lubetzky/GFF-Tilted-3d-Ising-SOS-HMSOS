-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CanonicalFermionsCoordinateCompletion
public import TiltedIsing.Impl.RG.ExactSectorCoefficientRatio

/-! # Fixed-sector projection for the actual SOS completion
§4.2 [`sec:sos-canonical`]. The honeycomb-parity input is exactly the frozen parity-sign Prop.
No twisted inverse is used. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG Filter Topology
noncomputable section
open scoped Classical BigOperators

/-- Canonical completion with the edge-source observable, eq. (4.8) [`eq:signed-canonical-sum`].
The input `S` is the sum of edge sources of the matching. -/
def sosCanonicalSectorWeight (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : ℂ :=
  ((sosCanonicalCompletion K hK B M).toReal : ℂ) * Complex.exp (S M)

/-- The actual signed matching polynomial with `y₁=1`; coefficients
are the canonical weights with the arbitrary edge-source observable. -/
def sosCanonicalSectorPolynomial (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
    (ω : Fin 3 → ℂ) : MvPolynomial (Fin 2) ℂ := by
  letI := honeycombTorusMatchingFintype n Θ₁ Θ₂
  exact ∑ M, MvPolynomial.monomial
    (exactSectorTwoExponent (fun i => lozengeCount n Θ₁ Θ₂ M i))
    (sosCanonicalSectorWeight K hK B S M * (torusMatchingSign n Θ₁ Θ₂ M : ℂ) *
      torusSectorMonomial ω (fun i => lozengeCount n Θ₁ Θ₂ M i))

/-- Exactly the physical matchings contribute to the target bivariate
coefficient. This statement makes no use of determinant signs. -/
theorem sosCanonicalSectorPolynomial_coeff (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
    (ω : Fin 3 → ℂ) :
    (sosCanonicalSectorPolynomial K hK B S ω).coeff
      (exactSectorTargetExponent n Θ₁ Θ₂) =
    torusSignedFixedCountCoefficient (physicalTorusOrientationCounts n Θ₁ Θ₂)
      (sosCanonicalSectorWeight K hK B S) ω (torusMatchingSign n Θ₁ Θ₂) := by
  letI := honeycombTorusMatchingFintype n Θ₁ Θ₂
  have he (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
      exactSectorTwoExponent (fun i => lozengeCount n Θ₁ Θ₂ M i) =
        exactSectorTargetExponent n Θ₁ Θ₂ ↔
      ∀ i, lozengeCount n Θ₁ Θ₂ M i = physicalTorusOrientationCounts n Θ₁ Θ₂ i := by
    rw [← exactSector_orientationCounts,exactSector_twoCounts]
    constructor
    · intro h
      have h₁ := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      have h₂ := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
      exact ⟨h₁,by simpa [exactSectorTwoExponent,exactSectorTargetExponent,
        physicalTorusOrientationCounts,pow_two] using h₂⟩
    · rintro ⟨h₁,h₂⟩
      apply Finsupp.ext
      intro i
      fin_cases i
      · exact h₁
      · simpa [exactSectorTwoExponent,exactSectorTargetExponent,
          physicalTorusOrientationCounts,pow_two] using h₂
  unfold sosCanonicalSectorPolynomial torusSignedFixedCountCoefficient torusFixedCountSector
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro M _
  simp only [he M,torusSectorMonomial]

/-- The physical-sector sum of the actual canonical weights with an
arbitrary matching observable, the proof of Proposition 4.11 [`prop:exact-sector`]. -/
def sosCanonicalPhysicalSourceSum (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ) : ℂ :=
  ∑ M ∈ exactSectorPhysicalMatchings n Θ₁ Θ₂,
    sosCanonicalSectorWeight K hK B S M

/-- The bivariate physical coefficient factors by the source's common
sign and auxiliary-weight monomial, conditional on the honeycomb-parity input. -/
theorem sosCanonicalSectorCoefficient_factor_of_paritySignInput
    (hInput : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
    (ω : Fin 3 → ℂ)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM₀ : M₀ ∈ exactSectorPhysicalMatchings n Θ₁ Θ₂) :
    (sosCanonicalSectorPolynomial K hK B S ω).coeff
      (exactSectorTargetExponent n Θ₁ Θ₂) =
      ((torusMatchingSign n Θ₁ Θ₂ M₀ : ℂ) *
        torusSectorMonomial ω (physicalTorusOrientationCounts n Θ₁ Θ₂)) *
      sosCanonicalPhysicalSourceSum K hK B S := by
  rw [sosCanonicalSectorPolynomial_coeff,
    torusFixedCountCoefficient_factor_of_paritySignInput n Θ₁ Θ₂
      (physicalTorusOrientationCounts n Θ₁ Θ₂) _ ω M₀ hInput
      ((exactSector_orientationCounts n Θ₁ Θ₂ M₀).mp (Finset.mem_filter.mp hM₀).2)]
  unfold torusPositiveFixedCountSum sosCanonicalPhysicalSourceSum
  rw [← exactSectorPhysicalMatchings_eq_counts]

/-- The actual zero-source physical sum is positive once all canonical
matching weights are finite. It is not a nonvanishing premise. -/
theorem sosCanonicalPhysicalSourceSum_zero_pos_of_finite
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (hf : ∀ M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂),
      sosCanonicalCompletion K hK B M ≠ ⊤) :
    0 < (sosCanonicalPhysicalSourceSum K hK B (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0)).re ∧
      sosCanonicalPhysicalSourceSum K hK B (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0) ≠ 0 := by
  have hpos (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
      0 < (sosCanonicalCompletion K hK B M).toReal :=
    ENNReal.toReal_pos ((lt_of_lt_of_le (by norm_num) (sosCanonicalCompletion_one_le K hK B M))).ne' (hf M)
  have hp : 0 < ∑ M ∈ exactSectorPhysicalMatchings n Θ₁ Θ₂,
      (sosCanonicalCompletion K hK B M).toReal :=
    Finset.sum_pos (fun M _ => hpos M) (exactSectorPhysicalMatchings_nonempty n Θ₁ Θ₂)
  have hre : (sosCanonicalPhysicalSourceSum K hK B (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0)).re =
      ∑ M ∈ exactSectorPhysicalMatchings n Θ₁ Θ₂,
        (sosCanonicalCompletion K hK B M).toReal := by
    simp [sosCanonicalPhysicalSourceSum,sosCanonicalSectorWeight]
  refine ⟨hre.symm ▸ hp,?_⟩
  intro hz
  have hh := congrArg Complex.re hz
  rw [hre] at hh
  exact (ne_of_gt hp) hh

/-- The nonzero-coefficient and ratio part of the exact-sector projection,
with the actual canonical partition weights. Only the honeycomb-parity input is conditional;
no nonempty-sector, finiteness, or denominator premise is imposed. -/
theorem sosCanonicalSectorCoefficientRatio_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement)
    (hInput : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
    ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
    ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
    let w := fun r => (ω r : ℂ)
    let k := exactSectorTargetExponent n Θ₁ Θ₂
    (sosCanonicalSectorPolynomial K hK B (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0) w).coeff k ≠ 0 ∧
      ∀ S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ,
      (sosCanonicalSectorPolynomial K hK B S w).coeff k /
        (sosCanonicalSectorPolynomial K hK B (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0) w).coeff k =
        sosCanonicalPhysicalSourceSum K hK B S /
          sosCanonicalPhysicalSourceSum K hK B (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0) := by
  filter_upwards [sosCanonicalFermions_completionIdentity_of_mixedEnvelopes hMixed K hK] with β hβ
  obtain ⟨N, hN⟩ := hβ
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn hs B ω hω
  have hfinite := (hN n Θ₁ Θ₂ hn hs B).1
  dsimp only
  obtain ⟨M₀,hM₀⟩ := exactSectorPhysicalMatchings_nonempty n Θ₁ Θ₂
  have hmono : torusSectorMonomial (fun r => (ω r : ℂ))
      (physicalTorusOrientationCounts n Θ₁ Θ₂) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro r _
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hω r).ne')
  have hsign : (torusMatchingSign n Θ₁ Θ₂ M₀ : ℂ) ≠ 0 := by
    rcases torusMatchingSign_unit n Θ₁ Θ₂ M₀ with hs | hs <;> rw [hs] <;> norm_num
  have hpref := mul_ne_zero hsign hmono
  have hden := (sosCanonicalPhysicalSourceSum_zero_pos_of_finite K hK B
    (fun M => (hfinite M).1)).2
  have factor (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ) :=
    sosCanonicalSectorCoefficient_factor_of_paritySignInput hInput K hK B S
    (ω := fun r => (ω r : ℂ)) (M₀ := M₀) (hM₀ := hM₀)
  rw [factor (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0)]
  refine ⟨mul_ne_zero hpref hden,?_⟩
  intro S
  rw [factor S]
  exact mul_div_mul_left _ _ hpref

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `sosCanonicalSectorWeight`

```lean
def sosCanonicalSectorWeight (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (S: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)): ℂ
```

### `sosCanonicalSectorPolynomial`

```lean
def sosCanonicalSectorPolynomial (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (S: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
 (ω : Fin 3 → ℂ): MvPolynomial (Fin 2) ℂ
```

### `sosCanonicalSectorPolynomial_coeff`

```lean
theorem sosCanonicalSectorPolynomial_coeff (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (S: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
 (ω : Fin 3 → ℂ):
 (sosCanonicalSectorPolynomial K hK B S ω).coeff
 (exactSectorTargetExponent n Θ₁ Θ₂) =
 torusSignedFixedCountCoefficient (physicalTorusOrientationCounts n Θ₁ Θ₂)
 (sosCanonicalSectorWeight K hK B S) ω (torusMatchingSign n Θ₁ Θ₂)
```

### `sosCanonicalPhysicalSourceSum`

```lean
def sosCanonicalPhysicalSourceSum (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (S: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ): ℂ
```

### `sosCanonicalSectorCoefficient_factor_of_paritySignInput`

```lean
theorem sosCanonicalSectorCoefficient_factor_of_paritySignInput
 (hInput: HoneycombTorusParitySignInput)
 (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (S: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
 (ω : Fin 3 → ℂ)
 (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hM₀ : M₀ ∈ exactSectorPhysicalMatchings n Θ₁ Θ₂):
 (sosCanonicalSectorPolynomial K hK B S ω).coeff
 (exactSectorTargetExponent n Θ₁ Θ₂) =
 ((torusMatchingSign n Θ₁ Θ₂ M₀ : ℂ) *
 torusSectorMonomial ω (physicalTorusOrientationCounts n Θ₁ Θ₂)) *
 sosCanonicalPhysicalSourceSum K hK B S
```

### `sosCanonicalPhysicalSourceSum_zero_pos_of_finite`

```lean
theorem sosCanonicalPhysicalSourceSum_zero_pos_of_finite
 (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (hf: ∀ M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂),
 sosCanonicalCompletion K hK B M ≠ ⊤):
 0 < (sosCanonicalPhysicalSourceSum K hK B (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0)).re ∧
 sosCanonicalPhysicalSourceSum K hK B (fun _ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) => 0) ≠ 0
```

### `sosCanonicalSectorCoefficientRatio_of_mixedEnvelopes`

```lean
theorem sosCanonicalSectorCoefficientRatio_of_mixedEnvelopes
 (hMixed: SosMixedEnvelopesStatement)
 (hInput: HoneycombTorusParitySignInput)
 (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
 let w
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
