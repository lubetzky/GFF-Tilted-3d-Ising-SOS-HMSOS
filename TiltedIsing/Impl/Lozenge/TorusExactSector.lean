-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusParity

/-!
# Exact orientation sectors on the honeycomb torus

The physical monodromy sector and the exact-sector algebra in
§4.1.1 [`sec:canonical-extension`]; the proof of Proposition 4.11 [`prop:exact-sector`]. The determinant-sign
steps below remain conditional on the explicit parity-sign input; they are not unconditional source results.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open scoped BigOperators
open TiltedIsing.Impl.Dimers

/-- The target orientation counts of the physical sector, the proof of Proposition 4.11 [`prop:exact-sector`]. -/
def physicalTorusOrientationCounts (n Θ₁ Θ₂ : ℕ+) : Fin 3 → ℕ
  | 0 => (n : ℕ) * (Θ₁ : ℕ)
  | 1 => (n : ℕ) * (Θ₂ : ℕ)
  | _ => (n : ℕ) * (n : ℕ)

/-- A torus matching has physical monodromy when its lifted height periods
are the third coordinates of the prescribed physical periods. The two basis
period relations determine the full height-period relation by additivity
(§4.1.1 [`sec:canonical-extension`]; the proof of Proposition 4.11 [`prop:exact-sector`]). -/
def IsGammaCompatibleTorusMatching (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : Prop :=
  ∀ p : HexCoord,
    matchingHeight
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
      (diagonalPeriods n Θ₁ Θ₂ p) =
        -(p.1 * (Θ₁ : ℕ) + p.2 * (Θ₂ : ℕ))

private theorem matchingPeriodMinor_eq_shiftForm (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    matchingPeriodMinor n Θ₁ Θ₂
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) 0 =
      (n : ℕ) * (Θ₁ : ℕ) - (n : ℕ) *
        (matchingHeight (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (diagonalPeriods n Θ₁ Θ₂ (1,0)) + (Θ₁ : ℕ)) +
        (Θ₁ : ℕ) * (matchingHeight (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (diagonalPeriods n Θ₁ Θ₂ (0,1)) + (Θ₂ : ℕ)) -
        (Θ₂ : ℕ) * (matchingHeight (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (diagonalPeriods n Θ₁ Θ₂ (1,0)) + (Θ₁ : ℕ)) ∧
    matchingPeriodMinor n Θ₁ Θ₂
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) 1 =
      (n : ℕ) * (Θ₂ : ℕ) - (n : ℕ) *
        (matchingHeight (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (diagonalPeriods n Θ₁ Θ₂ (0,1)) + (Θ₂ : ℕ)) +
        (Θ₂ : ℕ) * (matchingHeight (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (diagonalPeriods n Θ₁ Θ₂ (1,0)) + (Θ₁ : ℕ)) -
        (Θ₁ : ℕ) * (matchingHeight (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (diagonalPeriods n Θ₁ Θ₂ (0,1)) + (Θ₂ : ℕ)) ∧
    matchingPeriodMinor n Θ₁ Θ₂
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) 2 =
      (n : ℕ) * (n : ℕ) + (n : ℕ) *
        (matchingHeight (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (diagonalPeriods n Θ₁ Θ₂ (1,0)) + (Θ₁ : ℕ)) +
        (n : ℕ) * (matchingHeight (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (diagonalPeriods n Θ₁ Θ₂ (0,1)) + (Θ₂ : ℕ)) := by
  let m := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
  let k₁ := matchingHeight m (diagonalPeriods n Θ₁ Θ₂ (1,0)) + (Θ₁ : ℕ)
  let k₂ := matchingHeight m (diagonalPeriods n Θ₁ Θ₂ (0,1)) + (Θ₂ : ℕ)
  have hg₁ : matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (1,0)) =
      ((n : ℕ) + k₁, k₁, k₁ - (Θ₁ : ℕ)) := by
    ext <;> simp [matchingPeriodHom, k₁, diagonalPeriods_apply] <;> ring
  have hg₂ : matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (0,1)) =
      (k₂, (n : ℕ) + k₂, k₂ - (Θ₂ : ℕ)) := by
    ext <;> simp [matchingPeriodHom, k₂, diagonalPeriods_apply] <;> ring
  have hm0 : matchingPeriodMinor n Θ₁ Θ₂ m 0 =
      (matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (1,0))).2.1 *
        (matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (0,1))).2.2 -
        (matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (1,0))).2.2 *
        (matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (0,1))).2.1 := by
    simp [matchingPeriodMinor, matchingSectorPeriods, sectorProjection]
  have hm1 : matchingPeriodMinor n Θ₁ Θ₂ m 1 =
      (matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (1,0))).2.2 *
        (matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (0,1))).1 -
        (matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (1,0))).1 *
        (matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (0,1))).2.2 := by
    simp [matchingPeriodMinor, matchingSectorPeriods, sectorProjection]
  have hm2 : matchingPeriodMinor n Θ₁ Θ₂ m 2 =
      (matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (1,0))).1 *
        (matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (0,1))).2.1 -
        (matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (1,0))).2.1 *
        (matchingPeriodHom m ((diagonalPeriods n Θ₁ Θ₂).rangeRestrict (0,1))).1 := by
    simp [matchingPeriodMinor, matchingSectorPeriods, sectorProjection]
  have hforms : (matchingPeriodMinor n Θ₁ Θ₂ m 0 =
        (n : ℕ) * (Θ₁ : ℕ) - (n : ℕ) * k₁ + (Θ₁ : ℕ) * k₂ - (Θ₂ : ℕ) * k₁) ∧
      (matchingPeriodMinor n Θ₁ Θ₂ m 1 =
        (n : ℕ) * (Θ₂ : ℕ) - (n : ℕ) * k₂ + (Θ₂ : ℕ) * k₁ - (Θ₁ : ℕ) * k₂) ∧
      (matchingPeriodMinor n Θ₁ Θ₂ m 2 =
        (n : ℕ) * (n : ℕ) + (n : ℕ) * k₁ + (n : ℕ) * k₂) := by
    constructor
    · rw [hm0, hg₁, hg₂]
      ring
    · constructor
      · rw [hm1, hg₁, hg₂]
        ring
      · rw [hm2, hg₁, hg₂]
        ring
  simpa [m, k₁, k₂] using hforms

private theorem gammaCompatible_iff_basisPeriods (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    IsGammaCompatibleTorusMatching n Θ₁ Θ₂ M ↔
      matchingHeight
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (diagonalPeriods n Θ₁ Θ₂ (1,0)) = -((Θ₁ : ℕ) : ℤ) ∧
      matchingHeight
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
          (diagonalPeriods n Θ₁ Θ₂ (0,1)) = -((Θ₂ : ℕ) : ℤ) := by
  constructor
  · intro h
    exact ⟨by simpa using h (1,0), by simpa using h (0,1)⟩
  · rintro ⟨h₁, h₂⟩ p
    change matchingPeriodHeight n Θ₁ Θ₂
      (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) p = _
    rw [matchingPeriodHeight_apply]
    change matchingPeriodHeight n Θ₁ Θ₂
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) (1,0) = _ at h₁
    change matchingPeriodHeight n Θ₁ Θ₂
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) (0,1) = _ at h₂
    rw [h₁, h₂]
    ring

/-- Exact source-sector characterization: a torus matching has the physical
periods exactly when its orientation counts are
`(n Θ₁, n Θ₂, n²)` (the proof of Proposition 4.11 [`prop:exact-sector`]). -/
theorem exactSector_orientationCounts (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    IsGammaCompatibleTorusMatching n Θ₁ Θ₂ M ↔
      ∀ i : Fin 3,
        lozengeCount n Θ₁ Θ₂ M i = physicalTorusOrientationCounts n Θ₁ Θ₂ i := by
  constructor
  · intro hΓ i
    have hBasis := (gammaCompatible_iff_basisPeriods n Θ₁ Θ₂ M).mp hΓ
    have hForms := matchingPeriodMinor_eq_shiftForm n Θ₁ Θ₂ M
    have hk₁ : matchingHeight
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
        (diagonalPeriods n Θ₁ Θ₂ (1,0)) + (Θ₁ : ℕ) = 0 := by omega
    have hk₂ : matchingHeight
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
        (diagonalPeriods n Θ₁ Θ₂ (0,1)) + (Θ₂ : ℕ) = 0 := by omega
    have hminor := matchingPeriodMinor_eq_lozengeCount n Θ₁ Θ₂ M
    fin_cases i
    · have h := hminor 0
      rw [hForms.1, hk₁, hk₂] at h
      change lozengeCount n Θ₁ Θ₂ M 0 = _
      simpa [physicalTorusOrientationCounts] using (Int.natCast_inj.mp h).symm
    · have h := hminor 1
      rw [hForms.2.1, hk₁, hk₂] at h
      change lozengeCount n Θ₁ Θ₂ M 1 = _
      simpa [physicalTorusOrientationCounts] using (Int.natCast_inj.mp h).symm
    · have h := hminor 2
      rw [hForms.2.2, hk₁, hk₂] at h
      change lozengeCount n Θ₁ Θ₂ M 2 = _
      simpa [physicalTorusOrientationCounts] using (Int.natCast_inj.mp h).symm
  · intro hcounts
    have hBasis := (gammaCompatible_iff_basisPeriods n Θ₁ Θ₂ M).mpr ?_
    · exact hBasis
    · let m := M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)
      let k₁ := matchingHeight m (diagonalPeriods n Θ₁ Θ₂ (1,0)) + (Θ₁ : ℕ)
      let k₂ := matchingHeight m (diagonalPeriods n Θ₁ Θ₂ (0,1)) + (Θ₂ : ℕ)
      have hForms := matchingPeriodMinor_eq_shiftForm n Θ₁ Θ₂ M
      have hform0 : matchingPeriodMinor n Θ₁ Θ₂ m 0 =
          (n : ℕ) * (Θ₁ : ℕ) - (n : ℕ) * k₁ + (Θ₁ : ℕ) * k₂ -
            (Θ₂ : ℕ) * k₁ := by
        simpa [m, k₁, k₂] using hForms.1
      have hform2 : matchingPeriodMinor n Θ₁ Θ₂ m 2 =
          (n : ℕ) * (n : ℕ) + (n : ℕ) * k₁ + (n : ℕ) * k₂ := by
        simpa [m, k₁, k₂] using hForms.2.2
      have hminor := matchingPeriodMinor_eq_lozengeCount n Θ₁ Θ₂ M
      have h0 : matchingPeriodMinor n Θ₁ Θ₂ m 0 =
          ((n : ℕ) * (Θ₁ : ℕ) : ℤ) := by
        rw [hminor 0]
        exact_mod_cast hcounts 0
      have h2 : matchingPeriodMinor n Θ₁ Θ₂ m 2 =
          ((n : ℕ) * (n : ℕ) : ℤ) := by
        rw [hminor 2]
        exact_mod_cast hcounts 2
      have hproduct : (n : ℤ) * (k₁ + k₂) = 0 := by
        have hh := hform2
        rw [h2] at hh
        nlinarith
      have hnzero : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
      have hsum : k₁ + k₂ = 0 :=
        (mul_eq_zero.mp hproduct).resolve_left hnzero
      have hk₁ : k₁ = 0 := by
        have hh := hform0
        rw [h0] at hh
        have hprod : ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) : ℤ) * k₁ = 0 := by
          nlinarith [hsum]
        have hcoef : ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) : ℤ) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hprod).resolve_left hcoef
      have hk₂ : k₂ = 0 := by omega
      constructor <;> dsimp [m, k₁, k₂] at * <;> omega

/-- The fixed-sector coefficient ratio for arbitrary source-dependent
matching weights. The denominator nonvanishing is stated explicitly as the
well-definedness premise. This algebraic result is
conditional on the parity-sign input and is therefore not an unconditional
source proposition (the proof of Proposition 4.11 [`prop:exact-sector`]). -/
theorem exactSector_coefficientRatio_of_paritySignInput
    (n Θ₁ Θ₂ : ℕ+)
    {R : Type*} [Field R] [Algebra ℚ R]
    (weightA weightZero : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
    (auxWeight : Fin 3 → R)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hInput : HoneycombTorusParitySignInput)
    (hPhysical : IsGammaCompatibleTorusMatching n Θ₁ Θ₂ M₀)
    (hAux : ∀ i, auxWeight i ≠ 0)
    (hDenom : torusPositiveFixedCountSum
      (counts := physicalTorusOrientationCounts n Θ₁ Θ₂) weightZero ≠ 0) :
    torusSignedFixedCountCoefficient
        (physicalTorusOrientationCounts n Θ₁ Θ₂) weightZero auxWeight
        (torusMatchingSign n Θ₁ Θ₂) ≠ 0 ∧
    (torusSignedFixedCountCoefficient
        (physicalTorusOrientationCounts n Θ₁ Θ₂) weightA auxWeight
        (torusMatchingSign n Θ₁ Θ₂) /
      torusSignedFixedCountCoefficient
          (physicalTorusOrientationCounts n Θ₁ Θ₂) weightZero auxWeight
          (torusMatchingSign n Θ₁ Θ₂)) =
    (torusPositiveFixedCountSum
          (physicalTorusOrientationCounts n Θ₁ Θ₂) weightA /
      torusPositiveFixedCountSum
          (physicalTorusOrientationCounts n Θ₁ Θ₂) weightZero) := by
  classical
  let counts := physicalTorusOrientationCounts n Θ₁ Θ₂
  have hCounts : ∀ i, lozengeCount n Θ₁ Θ₂ M₀ i = counts i := by
    exact (exactSector_orientationCounts n Θ₁ Θ₂ M₀).mp hPhysical
  have hMonomial : torusSectorMonomial auxWeight counts ≠ 0 := by
    unfold torusSectorMonomial
    exact Finset.prod_ne_zero_iff.mpr (fun i hi => pow_ne_zero _ (hAux i))
  have hSign : (torusMatchingSign n Θ₁ Θ₂ M₀ : R) ≠ 0 := by
    rcases torusMatchingSign_unit n Θ₁ Θ₂ M₀ with hs | hs
    · rw [hs]
      norm_num
    · rw [hs]
      norm_num
  have hPrefactor :
      (torusMatchingSign n Θ₁ Θ₂ M₀ : R) * torusSectorMonomial auxWeight counts ≠ 0 :=
    mul_ne_zero hSign hMonomial
  have hDenom' : torusPositiveFixedCountSum counts weightZero ≠ 0 := by
    simpa [counts] using hDenom
  have hFactorA := torusFixedCountCoefficient_factor_of_paritySignInput
    n Θ₁ Θ₂ counts weightA auxWeight M₀ hInput hCounts
  have hFactorZero := torusFixedCountCoefficient_factor_of_paritySignInput
    n Θ₁ Θ₂ counts weightZero auxWeight M₀ hInput hCounts
  rw [hFactorA, hFactorZero]
  constructor
  · exact mul_ne_zero hPrefactor hDenom
  · field_simp [hPrefactor, hDenom']
    ring

/-- Four-character reconstruction and its coefficient bound for the actual
torus permutation sign, conditional on the parity-sign input. `weight`
represents any source choice, while the coefficient family is independent of
that weight (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem fourCharacterCanonical_of_paritySignInput
    (n Θ₁ Θ₂ : ℕ+)
    {R : Type*} [CommRing R] [Algebra ℚ R]
    (weight : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
    (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hInput : HoneycombTorusParitySignInput) :
    (∀ τ : TorusParityClass,
      |torusParitySectorFourierCoeff M₀ (torusMatchingSign n Θ₁ Θ₂) τ| ≤ 1) ∧
    torusPositiveCanonicalSum weight =
      ∑ τ : TorusParityClass,
        (algebraMap ℚ R
          (torusParitySectorFourierCoeff M₀ (torusMatchingSign n Θ₁ Θ₂) τ)) *
          torusSignedSeamSum weight (torusMatchingSign n Θ₁ Θ₂) M₀ τ := by
  constructor
  · intro τ
    exact torusParitySectorFourierCoeff_abs_le_one n Θ₁ Θ₂ M₀
      (torusMatchingSign n Θ₁ Θ₂) (torusMatchingSign_unit n Θ₁ Θ₂) τ
  · exact torusFourCharacterCanonicalSum_of_paritySignInput n Θ₁ Θ₂
      weight M₀ hInput

end TiltedIsing.Impl.Lozenge

end

/-!
## Unconditional helper — equal counts give equal height periods

```lean
theorem matchingPeriodHeight_eq_of_lozengeCount_eq (n Θ₁ Θ₂ : ℕ+)
 (M N: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hcounts: ∀ i: Fin 3, lozengeCount n Θ₁ Θ₂ M i =
 lozengeCount n Θ₁ Θ₂ N i):
 matchingPeriodHeight n Θ₁ Θ₂
 (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) =
 matchingPeriodHeight n Θ₁ Θ₂
 (N.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))
```

- `n, Θ₁, Θ₂` are the positive torus periods; `M` and `N` quantify over all torus matchings.
- `hcounts` is the hypothesis of equal counts in each of the three orientations.
- The conclusion is equality of the lifted height period homomorphisms; the finite quotient telescope proves it without a parity-sign input.
- Source: the equal-count height-period step cited for the proof of Proposition 4.11 [`prop:exact-sector`] sign argument.

## `exactSector_orientationCounts`

```lean
theorem exactSector_orientationCounts (n Θ₁ Θ₂ : ℕ+)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)):
 IsGammaCompatibleTorusMatching n Θ₁ Θ₂ M ↔
 ∀ i: Fin 3,
 lozengeCount n Θ₁ Θ₂ M i = physicalTorusOrientationCounts n Θ₁ Θ₂ i
```

- The positive integers `n, Θ₁, Θ₂` are the fixed period data in the first binder.
- “For every torus tiling” is the matching binder `M` on `diagonalLattice n Θ₁ Θ₂`.
- The physical monodromy sector `M_Γ` is the left-hand predicate `IsGammaCompatibleTorusMatching`.
- The prescribed physical counts `(n Θ₁, n Θ₂, n²)` are the right-hand predicate, with each orientation quantified by `i: Fin 3`.
- The total-count identity `N₁ + N₂ + N₃ = N₀` is available separately as `lozengeCount_sum`; the equivalence states the stronger three-count form from the proof of Proposition 4.11 [`prop:exact-sector`].

Source: the proof of Proposition 4.11 [`prop:exact-sector`].

## Conditional helper — fixed-count sign

```lean
theorem torusMatchingSign_eq_of_lozengeCount_eq_of_paritySignInput
 (n Θ₁ Θ₂ : ℕ+)
 (M N: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hInput: HoneycombTorusParitySignInput)
 (hCounts: ∀ i: Fin 3, lozengeCount n Θ₁ Θ₂ M i =
 lozengeCount n Θ₁ Θ₂ N i):
 torusMatchingSign n Θ₁ Θ₂ M = torusMatchingSign n Θ₁ Θ₂ N
```

- The source pair `M, M'` and equal orientation counts are `M`, `N`, and `hCounts`.
- The sign conclusion is the equality of their determinant permutation signs.
- `hInput` is the distinct conditional dependency required; this helper is not the unconditional source node.

## Conditional helper — sign factorization through parity classes

```lean
theorem torusMatchingSign_factor_of_paritySignInput
 (n Θ₁ Θ₂ : ℕ+)
 (M₀ M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hInput: HoneycombTorusParitySignInput):
 torusMatchingSign n Θ₁ Θ₂ M =
 torusParitySectorSign M₀ (torusMatchingSign n Θ₁ Θ₂)
 (torusHeightParityClass n Θ₁ Θ₂ M₀ M)
```

- `M₀` is the fixed parity-class reference and `M` is the arbitrary matching quantified by the source.
- The class `torusHeightParityClass ... M₀ M` is the relative pair of height-period parities; the conclusion factors the sign through that class.
- `hInput` is the explicitly conditional sign statement.

## Unconditional helper — fixed-count coefficient extraction

```lean
theorem torusSignedFixedCountCoefficient_eq_sourcePolynomial_coeff
 (n Θ₁ Θ₂ : ℕ+)
 {R: Type*} [CommRing R] [Algebra ℚ R]
 (counts: Fin 3 → ℕ)
 (weight: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
 (sourceWeight: Fin 3 → R)
 (sign: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → ℤ):
 torusSignedFixedCountCoefficient counts weight sourceWeight sign =
 (torusSignedSourcePolynomial weight sourceWeight sign).coeff
 (torusCountExponent counts)
```

- `counts` is the fixed orientation-count vector; `weight`, `sourceWeight`, and `sign` are the arbitrary data in the signed source polynomial.
- The conclusion identifies the fixed-count signed sum with the corresponding multivariate polynomial coefficient, unconditionally.

## Conditional helper — fixed-count coefficient factorization

```lean
theorem torusFixedCountCoefficient_factor_of_paritySignInput
 (n Θ₁ Θ₂ : ℕ+)
 {R: Type*} [CommRing R] [Algebra ℚ R]
 (counts: Fin 3 → ℕ)
 (weight: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
 (sourceWeight: Fin 3 → R)
 (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hInput: HoneycombTorusParitySignInput)
 (hCounts: ∀ i, lozengeCount n Θ₁ Θ₂ M₀ i = counts i):
 torusSignedFixedCountCoefficient counts weight sourceWeight
 (torusMatchingSign n Θ₁ Θ₂) =
 ((torusMatchingSign n Θ₁ Θ₂ M₀ : R) *
 torusSectorMonomial sourceWeight counts) *
 torusPositiveFixedCountSum counts weight
```

- `counts` fixes the sector, `weight` is the arbitrary source-dependent weight, and `sourceWeight` supplies the orientation monomial.
- `M₀` and `hCounts` witness the selected target sector.
- The conclusion factors out the common sign and orientation-weight monomial; sign constancy is conditional on `hInput`.

## Conditional helper — coefficient projection ratio

```lean
theorem exactSector_coefficientRatio_of_paritySignInput
 (n Θ₁ Θ₂ : ℕ+)
 {R: Type*} [Field R] [Algebra ℚ R]
 (weightA weightZero: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
 (auxWeight: Fin 3 → R)
 (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hInput: HoneycombTorusParitySignInput)
 (hPhysical: IsGammaCompatibleTorusMatching n Θ₁ Θ₂ M₀)
 (hAux: ∀ i, auxWeight i ≠ 0)
 (hDenom: torusPositiveFixedCountSum
 (counts := physicalTorusOrientationCounts n Θ₁ Θ₂) weightZero ≠ 0):
 torusSignedFixedCountCoefficient
 (physicalTorusOrientationCounts n Θ₁ Θ₂) weightZero auxWeight
 (torusMatchingSign n Θ₁ Θ₂) ≠ 0 ∧
 (torusSignedFixedCountCoefficient
 (physicalTorusOrientationCounts n Θ₁ Θ₂) weightA auxWeight
 (torusMatchingSign n Θ₁ Θ₂) /
 torusSignedFixedCountCoefficient
 (physicalTorusOrientationCounts n Θ₁ Θ₂) weightZero auxWeight
 (torusMatchingSign n Θ₁ Θ₂)) =
 (torusPositiveFixedCountSum
 (physicalTorusOrientationCounts n Θ₁ Θ₂) weightA /
 torusPositiveFixedCountSum
 (physicalTorusOrientationCounts n Θ₁ Θ₂) weightZero)
```

- All source-dependent matching weights are represented by `weightA`; `weightZero` is the zero-source weight.
- The auxiliary orientation weights are `auxWeight`; the common prefactor cancels in the quotient.
- `hPhysical` is the physical-sector membership clause and `exactSector_orientationCounts` converts it to the target count vector.
- The zero-source denominator is the explicit well-definedness premise `hDenom`; its signed coefficient is proved nonzero.
- The parity-sign input `hInput` is the only additional conditional proof dependency. This is a helper, not an unconditional source result.

## Conditional helper — four-character canonical identity

```lean
theorem fourCharacterCanonical_of_paritySignInput
 (n Θ₁ Θ₂ : ℕ+)
 {R: Type*} [CommRing R] [Algebra ℚ R]
 (weight: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂) → R)
 (M₀ : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hInput: HoneycombTorusParitySignInput):
 (∀ τ : TorusParityClass,
 |torusParitySectorFourierCoeff M₀ (torusMatchingSign n Θ₁ Θ₂) τ| ≤ 1) ∧
 torusPositiveCanonicalSum weight =
 ∑ τ : TorusParityClass,
 (algebraMap ℚ R
 (torusParitySectorFourierCoeff M₀ (torusMatchingSign n Θ₁ Θ₂) τ)) *
 torusSignedSeamSum weight (torusMatchingSign n Θ₁ Θ₂) M₀ τ
```

- The source quantifier “all sources A” is represented by arbitrary `weight`.
- The coefficient bound is its first conjunct; the four-character reconstruction is its second.
- `M₀` fixes relative parity classes and the coefficient definition does not depend on `weight`.
- `hInput` remains an explicit condition, so this helper is not an unconditional source declaration.

The torus-source-bound clause is not declared here.
-/
