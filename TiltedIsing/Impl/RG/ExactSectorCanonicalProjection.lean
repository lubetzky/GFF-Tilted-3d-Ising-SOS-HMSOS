-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CanonicalCompletionBounds
public import TiltedIsing.Impl.Lozenge.TorusExactSector

/-! # Fixed-count projection of the actual canonical matching weights

See the proof of Proposition 4.11 [`prop:exact-sector`]. This identifies the coefficient of the signed matching
polynomial. Identification with the Berezin polynomial and two-variable
Fourier extraction are separate steps, not premises of this helper.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.Sos
noncomputable section
open scoped Classical BigOperators

/-- Finite physical monodromy sector, Proposition 4.11 [`prop:exact-sector`]; the proof of Proposition 4.11 [`prop:exact-sector`]. -/
def exactSectorPhysicalMatchings (n Θ₁ Θ₂ : ℕ+) :
    Finset (HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :=
  (honeycombTorusMatchingFintype n Θ₁ Θ₂).elems.filter
    (IsGammaCompatibleTorusMatching n Θ₁ Θ₂)

/-- Selecting all target orientation counts is the physical sector. -/
theorem exactSectorPhysicalMatchings_eq_counts (n Θ₁ Θ₂ : ℕ+) :
    exactSectorPhysicalMatchings n Θ₁ Θ₂ =
      torusFixedCountSector (physicalTorusOrientationCounts n Θ₁ Θ₂) := by
  ext M
  simp only [exactSectorPhysicalMatchings,Finset.mem_filter,Fintype.complete,
    true_and,torusFixedCountSector,Finset.mem_univ]
  exact exactSector_orientationCounts n Θ₁ Θ₂ M

/-- Canonical completion with the edge-source observable, eq. (4.8) [`eq:signed-canonical-sum`].
The input `S` is the sum of edge sources of the matching. -/
def exactSectorCanonicalWeight (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : ℂ :=
  ((canonicalCompletion K hK β hR M).toReal : ℂ) * Complex.exp (S M)

/-- The prescribed coefficient of the canonical signed matching
polynomial, conditional only on the torus sign input.
This is the algebraic coefficient identity of the proof of Proposition 4.11 [`prop:exact-sector`]. -/
theorem exactSectorCanonicalProjection_of_paritySignInput
    (hInput : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
    (ω : Fin 3 → ℂ)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM₀ : IsGammaCompatibleTorusMatching n Θ₁ Θ₂ M₀) :
    (torusSignedSourcePolynomial (exactSectorCanonicalWeight K hK β hR S) ω
      (torusMatchingSign n Θ₁ Θ₂)).coeff
        (torusCountExponent (physicalTorusOrientationCounts n Θ₁ Θ₂)) =
      ((torusMatchingSign n Θ₁ Θ₂ M₀ : ℂ) *
        torusSectorMonomial ω (physicalTorusOrientationCounts n Θ₁ Θ₂)) *
      ∑ M ∈ exactSectorPhysicalMatchings n Θ₁ Θ₂,
        exactSectorCanonicalWeight K hK β hR S M := by
  rw [← torusSignedFixedCountCoefficient_eq_sourcePolynomial_coeff]
  rw [torusFixedCountCoefficient_factor_of_paritySignInput n Θ₁ Θ₂
    (physicalTorusOrientationCounts n Θ₁ Θ₂) _ ω M₀ hInput
      ((exactSector_orientationCounts n Θ₁ Θ₂ M₀).mp hM₀)]
  rw [exactSectorPhysicalMatchings_eq_counts]
  rfl

/-- Since every matching has `N₀` tiles, its last two counts determine
all three. Thus setting `y₁ = 1` retains exact sector selection,
the proof of Proposition 4.11 [`prop:exact-sector`]. -/
theorem exactSector_twoCounts (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    IsGammaCompatibleTorusMatching n Θ₁ Θ₂ M ↔
      lozengeCount n Θ₁ Θ₂ M 1 = (n : ℕ)*(Θ₂ : ℕ) ∧
      lozengeCount n Θ₁ Θ₂ M 2 = (n : ℕ)^2 := by
  rw [exactSector_orientationCounts]
  constructor
  · intro h
    exact ⟨h 1,by simpa [physicalTorusOrientationCounts,pow_two] using h 2⟩
  · rintro ⟨h₁,h₂⟩ i
    have hs := lozengeCount_sum n Θ₁ Θ₂ M
    simp only [Fin.sum_univ_three] at hs
    fin_cases i
    · change lozengeCount n Θ₁ Θ₂ M 0 = (n : ℕ)*(Θ₁ : ℕ)
      simp only [torusArea] at hs
      nlinarith
    · exact h₁
    · simpa [physicalTorusOrientationCounts,pow_two] using h₂

/-- The two exponents left after setting `y₁=1`, eq. (4.7) [`eq:exact-sector-ratio`]. -/
def exactSectorTwoExponent (counts : Fin 3 → ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin 2 => counts i.succ)

/-- Target two-variable exponent `(n Θ₂,n²)`, eq. (4.7) [`eq:exact-sector-ratio`]. -/
def exactSectorTargetExponent (n Θ₁ Θ₂ : ℕ+) : Fin 2 →₀ ℕ :=
  exactSectorTwoExponent (physicalTorusOrientationCounts n Θ₁ Θ₂)

/-- The actual signed matching polynomial with `y₁=1`; coefficients
are the canonical weights with the arbitrary edge-source observable. -/
def exactSectorCanonicalPolynomial (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
    (ω : Fin 3 → ℂ) : MvPolynomial (Fin 2) ℂ := by
  letI := honeycombTorusMatchingFintype n Θ₁ Θ₂
  exact ∑ M, MvPolynomial.monomial
    (exactSectorTwoExponent (fun i => lozengeCount n Θ₁ Θ₂ M i))
    (exactSectorCanonicalWeight K hK β hR S M * (torusMatchingSign n Θ₁ Θ₂ M : ℂ) *
      torusSectorMonomial ω (fun i => lozengeCount n Θ₁ Θ₂ M i))

/-- Exactly the physical matchings contribute to the target bivariate
coefficient. This statement makes no use of determinant signs. -/
theorem exactSectorCanonicalPolynomial_coeff (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (S : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℂ)
    (ω : Fin 3 → ℂ) :
    (exactSectorCanonicalPolynomial K hK β hR S ω).coeff
      (exactSectorTargetExponent n Θ₁ Θ₂) =
    torusSignedFixedCountCoefficient (physicalTorusOrientationCounts n Θ₁ Θ₂)
      (exactSectorCanonicalWeight K hK β hR S) ω (torusMatchingSign n Θ₁ Θ₂) := by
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
  unfold exactSectorCanonicalPolynomial torusSignedFixedCountCoefficient torusFixedCountSector
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro M _
  simp only [he M,torusSectorMonomial]

end
end TiltedIsing.Impl.RG
