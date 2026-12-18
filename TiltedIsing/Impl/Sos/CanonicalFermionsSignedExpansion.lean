-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CanonicalFermionsSectorProjection
public import TiltedIsing.Impl.RG.ExactSectorSignedMatchingSum

/-! # Exact SOS Berezin matching expansion
§4.2 [`sec:sos-canonical`], valid at singular twists. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG Filter Topology
noncomputable section
open scoped Classical BigOperators
local instance sosSignedSites (n Θ₁ Θ₂ : ℕ+) :
    Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
local instance sosSignedMatchings (n Θ₁ Θ₂ : ℕ+) :
    Fintype (HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :=
  honeycombTorusMatchingFintype n Θ₁ Θ₂

/-- The unnormalized source Berezin polynomial with actual canonical
coefficients in fixed black/white coordinates, §4.1 [`sec:history-image-law`]. It
uses the pattern algebra's exact finite exponential. -/
def sosCanonicalBerezin (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (ω : Fin 3 → ℝ) (y : Fin 3 → ℂ) (A : PeriodicTile n Θ₁ Θ₂ → ℂ) : ℂ :=
  bipartitePatternBerezinIntegral (sosCanonicalCoordinateCoefficient K hK B)
    (exactSectorCoordinateKernel n Θ₁ Θ₂ (fun r => (ω r : ℂ)) y)
    (fun p => A (exactSectorPairTile n Θ₁ Θ₂ p))

/-- `prop:exact-sector#signed-matching-sum`, the proof of Proposition 4.11 [`prop:exact-sector`].
All torus sectors occur, the completion is the actual canonical finite
collection sum, and weights and sources are arbitrary as in the source.
The canonical low-temperature regime is uniform in the torus. No
parity-sign input or invertibility assumption is used in this step. -/
theorem sosCanonical_signedMatchingSum
    (hMixed : SosMixedEnvelopesStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
    ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
    ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ∀ (A : PeriodicTile n Θ₁ Θ₂ → ℂ),
    sosCanonicalBerezin K hK B ω y A =
      ∑ M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂),
        (torusMatchingSign n Θ₁ Θ₂ M : ℂ) *
          ((sosCanonicalCompletion K hK B M).toReal : ℂ) *
          (∏ r : Fin 3, (ω r : ℂ) ^ lozengeCount n Θ₁ Θ₂ M r *
            y r ^ lozengeCount n Θ₁ Θ₂ M r) *
          Complex.exp (exactSectorMatchingSource M A) := by
  filter_upwards [sosCanonicalFermions_completionIdentity_of_mixedEnvelopes hMixed K hK] with β hβ
  obtain ⟨N, hN⟩ := hβ
  refine ⟨N, ?_⟩
  intro n Θ₁ Θ₂ hn hs B ω _ y _ A
  have hfinite := (hN n Θ₁ Θ₂ hn hs B).1
  unfold sosCanonicalBerezin
  rw [exactSector_signedMatchingSum_coordinates]
  apply Finset.sum_congr rfl
  intro M _
  rw [sosCanonicalCoordinatePolynomial_eq_completion_of_finite K hK B M
    (hfinite M).1]
  congr 2
  unfold bipartiteMatchingSourceSum exactSectorMatchingSource
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  rw [exactSectorPairTile_matchingEdge]

/-- Evaluating the bivariate polynomial gives exactly the canonical
unnormalized Berezin polynomial, also at singular twists. -/
theorem sosCanonicalSectorPolynomial_eval
    (hMixed : SosMixedEnvelopesStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
    ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
    ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ∀ (A : PeriodicTile n Θ₁ Θ₂ → ℂ),
    sosCanonicalBerezin K hK B ω y A =
      MvPolynomial.eval (fun i : Fin 2 => y i.succ)
        (sosCanonicalSectorPolynomial K hK B
          (fun M => exactSectorMatchingSource M A) (fun r => (ω r : ℂ))) := by
  filter_upwards [sosCanonical_signedMatchingSum hMixed K hK] with β hβ
  obtain ⟨N,hβ⟩ := hβ
  refine ⟨N,?_⟩
  intro n Θ₁ Θ₂ hn hs B ω hω y hy A
  rw [hβ n Θ₁ Θ₂ hn hs B ω hω y hy A]
  unfold sosCanonicalSectorPolynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro M _
  rw [MvPolynomial.eval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [sosCanonicalSectorWeight,torusSectorMonomial,exactSectorTwoExponent,
    Finsupp.coe_equivFunOnFinite_symm,Fin.prod_univ_two,Fin.prod_univ_three,hy] <;> ring

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `sosCanonicalBerezin`

```lean
def sosCanonicalBerezin (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (ω : Fin 3 → ℝ) (y: Fin 3 → ℂ) (A: PeriodicTile n Θ₁ Θ₂ → ℂ): ℂ
```

### `sosCanonical_signedMatchingSum`

```lean
theorem sosCanonical_signedMatchingSum
 (hMixed: SosMixedEnvelopesStatement)
 (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
 ∀ (y: Fin 3 → ℂ), y 0 = 1 → ∀ (A: PeriodicTile n Θ₁ Θ₂ → ℂ),
 sosCanonicalBerezin K hK B ω y A =
 ∑ M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂),
 (torusMatchingSign n Θ₁ Θ₂ M: ℂ) *
 ((sosCanonicalCompletion K hK B M).toReal: ℂ) *
 (∏ r: Fin 3, (ω r: ℂ) ^ lozengeCount n Θ₁ Θ₂ M r *
 y r ^ lozengeCount n Θ₁ Θ₂ M r) *
 Complex.exp (exactSectorMatchingSource M A)
```

### `sosCanonicalSectorPolynomial_eval`

```lean
theorem sosCanonicalSectorPolynomial_eval
 (hMixed: SosMixedEnvelopesStatement)
 (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
 ∀ (y: Fin 3 → ℂ), y 0 = 1 → ∀ (A: PeriodicTile n Θ₁ Θ₂ → ℂ),
 sosCanonicalBerezin K hK B ω y A =
 MvPolynomial.eval (fun i: Fin 2 => y i.succ)
 (sosCanonicalSectorPolynomial K hK B
 (fun M => exactSectorMatchingSource M A) (fun r => (ω r: ℂ)))
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
