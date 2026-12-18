-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.MatchingCylinderAncestorBudget
import Mathlib.Tactic

/-! # Infinite-cylinder contours in every matching sector

The matching-dependent period lattice and diagonal functional of the proof of Proposition 6.25 [`prop:ising-contour-kernel`], as required. The contour filling is
unique because two potentials with the same disagreements differ by a
global flip, and both vanish at the positive end.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open MatchingCylinder
noncomputable section

/-- The source matching-cylinder period lattice Γ_M (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def contourSectorLattice (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) : AddSubgroup Cube :=
  matchingPeriodLattice (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))

/-- The diagonal height functional descended to the matching cylinder
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
def contourSectorHeight (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :
    CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → ℝ :=
  (diagonal_height_function_node n Θ₁ Θ₂ M).2.1.choose

/-- The descended height agrees with the diagonal functional. -/
theorem contourSectorHeight_mk (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (x : Cube) :
    contourSectorHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk x) =
      diagonalHeightFunction n Θ₁ Θ₂ M x :=
  (diagonal_height_function_node n Θ₁ Θ₂ M).2.1.choose_spec x

/-- Every positive diagonal ray reaches the positive end, uniformly in sector. -/
theorem contourSectorHeight_diagonal (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (k : ℤ) :
    contourSectorHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk (k, k, k)) = (k : ℝ) := by
  rw [contourSectorHeight_mk]
  have h := (diagonal_height_function_node n Θ₁ Θ₂ M).2.2.1
  have he : diagonalHeightFunction n Θ₁ Θ₂ M (k, k, k) =
      (k : ℝ) * diagonalHeightFunction n Θ₁ Θ₂ M (1, 1, 1) := by
    simp only [diagonalHeightFunction, Int.cast_one]
    ring
  rw [he, h, mul_one]

/-- The infinite-cylinder zero-end contour carrier, for every matching sector
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
abbrev MatchingSectorContour (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :=
  Contour (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M)

/-- Zero-end fillings on a matching cylinder are unique (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFilling_unique (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (S : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)))
    (τ τ' : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (hτ : IsZeroEndFilling (contourSectorHeight n Θ₁ Θ₂ M) S τ)
    (hτ' : IsZeroEndFilling (contourSectorHeight n Θ₁ Θ₂ M) S τ') : τ = τ' := by
  obtain ⟨H, hH⟩ := hτ.1
  obtain ⟨H', hH'⟩ := hτ'.1
  obtain ⟨k, hk⟩ := exists_nat_gt (max H H')
  let c : Cube := ((k : ℤ), (k : ℤ), (k : ℤ))
  have hh : |contourSectorHeight n Θ₁ Θ₂ M (QuotientAddGroup.mk c)| = (k : ℝ) := by
    rw [contourSectorHeight_diagonal]
    simp
  have hzero : τ (QuotientAddGroup.mk c) = τ' (QuotientAddGroup.mk c) := by
    rw [hH _ (by rw [hh]; exact (le_max_left _ _).trans_lt hk),
      hH' _ (by rw [hh]; exact (le_max_right _ _).trans_lt hk)]
  have heq := TiltedIsing.Impl.binary_eq_of_same_disagreements
    (fun x : Cube => τ (QuotientAddGroup.mk x))
    (fun x : Cube => τ' (QuotientAddGroup.mk x))
    (fun x i => (hτ.2 (x, i)).trans (hτ'.2 (x, i)).symm) c hzero
  funext q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  exact congrFun heq x

/-- Support-carrier companion to the proof of Proposition 6.25 [`prop:ising-contour-kernel`], §6.6.1 [`sec:ising-bubbles`], on the infinite matching
cylinder of every matching sector. The threshold and contraction constant
are uniform in periods, matching sector, and any interface restrictions. -/
theorem isingAncestorBudget_matchingSectorCarrier :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ κβ : ℝ, 0 ≤ κβ ∧ κβ < 1 / 2 ∧
        ∀ (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (γ : MatchingSectorContour n Θ₁ Θ₂ M),
          Summable (fun δ : {δ : MatchingSectorContour n Θ₁ Θ₂ M // Incompatible γ δ} =>
            activity β δ.val * Real.exp (β / 8 * (mass δ.val : ℝ)) * (mass δ.val : ℝ)) ∧
          (∑' δ : {δ : MatchingSectorContour n Θ₁ Θ₂ M // Incompatible γ δ},
            activity β δ.val * Real.exp (β / 8 * (mass δ.val : ℝ)) * (mass δ.val : ℝ)) ≤
            κβ * (mass γ : ℝ) := by
  obtain ⟨β₀, hβ₀, h⟩ := ancestorBudget_allLattices
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ
  obtain ⟨κ, hκ, hκ', hb⟩ := h β hβ
  exact ⟨κ, hκ, hκ', fun n Θ₁ Θ₂ M γ =>
    (hb (contourSectorLattice n Θ₁ Θ₂ M) (contourSectorHeight n Θ₁ Θ₂ M) γ)⟩

end
end TiltedIsing.Impl.Ising
end

/-!
## Support-carrier companion (not the registered node)

```lean
theorem isingAncestorBudget_matchingSectorCarrier :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∃ κβ : ℝ, 0 ≤ κβ ∧ κβ < 1 / 2 ∧
        ∀ (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (γ : MatchingSectorContour n Θ₁ Θ₂ M),
          Summable (fun δ : {δ : MatchingSectorContour n Θ₁ Θ₂ M // Incompatible γ δ} =>
            activity β δ.val * Real.exp (β / 8 * (mass δ.val : ℝ)) * (mass δ.val : ℝ)) ∧
          (∑' δ : {δ : MatchingSectorContour n Θ₁ Θ₂ M // Incompatible γ δ},
            activity β δ.val * Real.exp (β / 8 * (mass δ.val : ℝ)) * (mass δ.val : ℝ)) ≤
            κβ * (mass γ : ℝ)
```

* Sufficiently large β: `∃ β₀, 0 < β₀ ∧ ∀ β, β₀ ≤ β → …`.
* `a = β/8`: the factor `Real.exp (β / 8 * (mass δ.val : ℝ))`.
* Every matching sector on the infinite cylinder: `n Θ₁ Θ₂ M` and
  `MatchingSectorContour`; the carrier has no height cutoff.
* Every contour γ: the last universally quantified parameter.
* Sum over incompatible γ′: the subtype `{δ // Incompatible γ δ}`.
* Activity and mass factor: `activity β δ.val` and `(mass δ.val : ℝ)`.
* Convergence of the real series: the `Summable` conjunct.
* At most κβ m(γ), κβ < 1/2: the inequality and `κβ < 1 / 2`.
* Uniformity: β₀ and κβ precede all periods and sector parameters.
* Interface restrictions: the sum includes all zero-end contours; a restriction
  is a subfamily of this carrier and can only decrease a nonnegative sum.

-/
