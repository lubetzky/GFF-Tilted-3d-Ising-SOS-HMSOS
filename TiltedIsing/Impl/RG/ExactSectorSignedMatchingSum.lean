-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ExactSectorCanonicalAlgebra
public import TiltedIsing.Impl.RG.CanonicalCompletionBounds

/-! # Signed canonical matching expansion on the physical torus

Eq. (4.8) [`eq:signed-canonical-sum`]. The coordinate order is fixed simultaneously on black
and white triangles. The interaction uses the actual canonical
coefficients and its matching polynomial is proved equal to the actual
canonical completion; neither identification is a premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical BigOperators
local instance signedMatchingSites (n Θ₁ Θ₂ : ℕ+) :
    Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
local instance signedMatchingMatchings (n Θ₁ Θ₂ : ℕ+) :
    Fintype (HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :=
  honeycombTorusMatchingFintype n Θ₁ Θ₂

/-- The unnormalized source Berezin polynomial with actual canonical
coefficients in fixed black/white coordinates, §4.1 [`sec:history-image-law`]. It
uses the pattern algebra's exact finite exponential. -/
def exactSectorCanonicalBerezin (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (ω : Fin 3 → ℝ) (y : Fin 3 → ℂ) (A : PeriodicTile n Θ₁ Θ₂ → ℂ) : ℂ :=
  bipartitePatternBerezinIntegral (exactSectorCoordinateCoefficient K hK β hR)
    (exactSectorCoordinateKernel n Θ₁ Θ₂ (fun r => (ω r : ℂ)) y)
    (fun p => A (exactSectorPairTile n Θ₁ Θ₂ p))

/-- The sum of edge sources on the original matching, enumerated once
at every black triangle (eq. (4.8) [`eq:signed-canonical-sum`]). -/
def exactSectorMatchingSource {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (A : PeriodicTile n Θ₁ Θ₂ → ℂ) : ℂ :=
  ∑ b : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)),
    A ((exactSectorCoordinateIndex n Θ₁ Θ₂ b,true),
      M.orientation (exactSectorCoordinateIndex n Θ₁ Θ₂ b,true))

/-- `prop:exact-sector#signed-matching-sum`, the proof of Proposition 4.11 [`prop:exact-sector`].
All torus sectors occur, the completion is the actual canonical finite
collection sum, and weights and sources are arbitrary as in the source.
The canonical low-temperature regime is uniform in the torus. No
parity-sign input or invertibility assumption is used in this step. -/
theorem exactSector_signedMatchingSum
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
    ∀ (n Θ₁ Θ₂ : ℕ+) (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ∀ (A : PeriodicTile n Θ₁ Θ₂ → ℂ),
    exactSectorCanonicalBerezin K hK β hR ω y A =
      ∑ M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂),
        (torusMatchingSign n Θ₁ Θ₂ M : ℂ) *
          ((canonicalCompletion K hK β hR M).toReal : ℂ) *
          (∏ r : Fin 3, (ω r : ℂ) ^ lozengeCount n Θ₁ Θ₂ M r *
            y r ^ lozengeCount n Θ₁ Θ₂ M r) *
          Complex.exp (exactSectorMatchingSource M A) := by
  filter_upwards [canonicalCompletion_eventually_finite_positive K hK] with β hβ
  obtain ⟨hR,hfinite⟩ := hβ
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ ω _ y _ A
  unfold exactSectorCanonicalBerezin
  rw [exactSector_signedMatchingSum_coordinates]
  apply Finset.sum_congr rfl
  intro M _
  rw [exactSectorCoordinatePolynomial_eq_completion_of_finite K hK β hR M
    (hfinite n Θ₁ Θ₂ M).1]
  congr 2
  unfold bipartiteMatchingSourceSum exactSectorMatchingSource
  apply Finset.sum_congr rfl
  intro b _
  dsimp only
  rw [exactSectorPairTile_matchingEdge]

/-! ## Statement — `prop:exact-sector#signed-matching-sum`

```lean
theorem exactSector_signedMatchingSum
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
    ∀ (n Θ₁ Θ₂ : ℕ+) (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ∀ (A : PeriodicTile n Θ₁ Θ₂ → ℂ),
    exactSectorCanonicalBerezin K hK β hR ω y A =
      ∑ M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂),
        (torusMatchingSign n Θ₁ Θ₂ M : ℂ) *
          ((canonicalCompletion K hK β hR M).toReal : ℂ) *
          (∏ r : Fin 3, (ω r : ℂ) ^ lozengeCount n Θ₁ Θ₂ M r *
            y r ^ lozengeCount n Θ₁ Θ₂ M r) *
          Complex.exp (exactSectorMatchingSource M A)
```

- Canonical family and its standing low-temperature regime: `K hK`, `∀ᶠ β`, `hR`; the actual `canonicalCoefficients` occur in `exactSectorCanonicalBerezin`.
- Every physical period triple: `n Θ₁ Θ₂`; the identity actually holds without a large-n restriction.
- Arbitrary positive auxiliary weights: `ω`, `∀ r, 0 < ω r`.
- Formal twists with the first variable specialized to one: `y`, `y 0 = 1`.
- Arbitrary edge sources: `A`, a function on the tile codes. Its black-anchored values are used once per matching edge.
- Unnormalized Berezin polynomial: `exactSectorCanonicalBerezin`, using the finite paired Grassmann pattern algebra.
- Sum over every perfect matching, including auxiliary sectors: `∑ M : HoneycombTorusMatching ...`.
- Determinant sign: `torusMatchingSign`; its coordinate conjugation is proved by `exactSectorMatching_sign`.
- Matching weight: the actual `canonicalCompletion` in the summand; `exactSectorCoordinatePolynomial_eq_completion_of_finite` proves the coordinate identification and its finiteness premise is discharged internally.
- Orientation monomial: the product over `r`, with original `lozengeCount` exponents on both `ω` and `y`.
- Edge-source exponential: `Complex.exp (exactSectorMatchingSource M A)`; this source sum enumerates original matching edges once at each black triangle.
- No constants or nonsingularity hypotheses occur.
-/

end
end TiltedIsing.Impl.RG
