-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.FillingGeometry
public import TiltedIsing.Impl.Ising.FillingGeometryPlanar

import Mathlib.Tactic

/-!
# Contour filling geometry

The bound in the proof of Proposition 6.25 [`prop:ising-contour-kernel`], on every matching sector and in the
planar case.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge

/-- A connected contour and its zero-end filling have diameter proportional to the contour
size, uniformly over matching sectors, including zero face densities. The planar case uses
`ell(x) = (x₁+x₂+x₃)/3` (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

## `isingContourKernel_fillingGeometry`

```lean
theorem isingContourKernel_fillingGeometry:
 ∃ C: ℝ, ∀ (n Θ₁ Θ₂ : ℕ+)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (γ : MatchingCylinderContour
 (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))),
 (∀ p ∈ matchingCylinderBoundary
 (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
 ∀ q ∈ matchingCylinderBoundary
 (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
 matchingCylinderDistanceBound p.1 q.1
 (C * (matchingCylinderContourSize γ : ℝ))) ∧
 (∀ p ∈ matchingCylinderBoundary
 (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
 ∀ q ∈ matchingCylinderBoundary
 (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
 |matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p -
 matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M q| ≤
 C * (matchingCylinderContourSize γ : ℝ)) ∧
 (∀ q, γ.filling q = true →
 ∃ p ∈ matchingCylinderBoundary
 (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
 matchingCylinderDistanceBound q p.1
 (C * (matchingCylinderContourSize γ : ℝ))) ∧
 (∀ x ∈ matchingCylinderContourRegion γ,
 ∀ y ∈ matchingCylinderContourRegion γ,
 matchingCylinderDistanceBound x y
 (C * (matchingCylinderContourSize γ : ℝ))) ∧
 (∀ δ : PlanarContour,
 (∀ p ∈ planarFillingBoundary δ.filling,
 ∀ q ∈ planarFillingBoundary δ.filling,
 planarDistanceBound p.1 q.1 (C * (planarContourSize δ : ℝ))) ∧
 (∀ p ∈ planarFillingBoundary δ.filling,
 ∀ q ∈ planarFillingBoundary δ.filling,
 |planarDiagonalHeight p.1 - planarDiagonalHeight q.1| ≤
 C * (planarContourSize δ : ℝ)) ∧
 (∀ x, δ.filling x = true →
 ∃ p ∈ planarFillingBoundary δ.filling,
 planarDistanceBound x p.1 (C * (planarContourSize δ : ℝ))) ∧
 (∀ x ∈ planarContourRegion δ,
 ∀ y ∈ planarContourRegion δ,
 planarDistanceBound x y (C * (planarContourSize δ : ℝ))))
```

- `C` is an absolute real constant, quantified before the cylinder and all sector parameters.
- For each matching cylinder and contour, the first four conclusions are contour diameter,
 diagonal-height range, filled-cube proximity, and diameter of filling plus contour anchors.
- `matchingCylinderDistanceBound` encodes the quotient ℓ∞ metric as a covering-lattice
 representative with coordinate norms bounded by the radius.
- The final conclusion is the planar analogue with the source height `(x₁+x₂+x₃)/3`.
- Every auxiliary matching sector is quantified; the same `C` covers zero face densities.
-/
theorem isingContourKernel_fillingGeometry :
    ∃ C : ℝ, ∀ (n Θ₁ Θ₂ : ℕ+)
      (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
      (γ : MatchingCylinderContour
        (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂))),
      (∀ p ∈ matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
        ∀ q ∈ matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
          matchingCylinderDistanceBound p.1 q.1
            (C * (matchingCylinderContourSize γ : ℝ))) ∧
      (∀ p ∈ matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
        ∀ q ∈ matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
          |matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p -
            matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M q| ≤
              C * (matchingCylinderContourSize γ : ℝ)) ∧
      (∀ q, γ.filling q = true →
        ∃ p ∈ matchingCylinderBoundary
          (M.lift_of_injective (quotientNeighbor_injective_positive n Θ₁ Θ₂)) γ.filling,
          matchingCylinderDistanceBound q p.1
            (C * (matchingCylinderContourSize γ : ℝ))) ∧
      (∀ x ∈ matchingCylinderContourRegion γ,
        ∀ y ∈ matchingCylinderContourRegion γ,
          matchingCylinderDistanceBound x y
            (C * (matchingCylinderContourSize γ : ℝ))) ∧
      (∀ δ : PlanarContour,
        (∀ p ∈ planarFillingBoundary δ.filling,
          ∀ q ∈ planarFillingBoundary δ.filling,
            planarDistanceBound p.1 q.1 (C * (planarContourSize δ : ℝ))) ∧
        (∀ p ∈ planarFillingBoundary δ.filling,
          ∀ q ∈ planarFillingBoundary δ.filling,
            |planarDiagonalHeight p.1 - planarDiagonalHeight q.1| ≤
              C * (planarContourSize δ : ℝ)) ∧
        (∀ x, δ.filling x = true →
          ∃ p ∈ planarFillingBoundary δ.filling,
            planarDistanceBound x p.1 (C * (planarContourSize δ : ℝ))) ∧
        (∀ x ∈ planarContourRegion δ,
          ∀ y ∈ planarContourRegion δ,
            planarDistanceBound x y (C * (planarContourSize δ : ℝ)))) := by
  refine ⟨12, ?_⟩
  intro n Θ₁ Θ₂ M γ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq
    have h := matchingCylinderContour_diameter γ p hp q hq
    have hm : matchingCylinderDistanceWithin p.1 q.1
        (12 * matchingCylinderContourSize γ) :=
      matchingCylinderDistanceWithin_mono h (by omega)
    simpa [Nat.cast_mul] using matchingCylinderDistanceWithin_to_bound hm
  · intro p hp q hq
    have h := matchingCylinderContour_heightRange n Θ₁ Θ₂ M γ p hp q hq
    calc
      |matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M p -
          matchingCylinderPlaquetteHeight n Θ₁ Θ₂ M q|
          ≤ 2 * (matchingCylinderContourSize γ : ℝ) := h
      _ ≤ 12 * (matchingCylinderContourSize γ : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  · intro q hq
    obtain ⟨p, hp, hdist⟩ := matchingCylinderContour_filledCube_near n Θ₁ Θ₂ M γ q hq
    have hm : matchingCylinderDistanceWithin q p.1
        (12 * matchingCylinderContourSize γ) :=
      matchingCylinderDistanceWithin_mono hdist (by omega)
    exact ⟨p, hp, by simpa [Nat.cast_mul] using matchingCylinderDistanceWithin_to_bound hm⟩
  · intro x hx y hy
    have h := matchingCylinderContourRegion_diameter n Θ₁ Θ₂ M γ x hx y hy
    simpa [Nat.cast_mul] using matchingCylinderDistanceWithin_to_bound h
  · intro δ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp q hq
      have h := planarContour_diameter δ p hp q hq
      have hm : planarDistanceWithin p.1 q.1 (12 * planarContourSize δ) :=
        planarDistanceWithin_mono h (by omega)
      simpa [Nat.cast_mul] using planarDistanceWithin_to_bound hm
    · intro p hp q hq
      have h := planarContour_heightRange δ p hp q hq
      calc
        |planarDiagonalHeight p.1 - planarDiagonalHeight q.1|
            ≤ 2 * (planarContourSize δ : ℝ) := h
        _ ≤ 12 * (planarContourSize δ : ℝ) :=
          mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
    · intro x hx
      obtain ⟨p, hp, hdist⟩ := planarContour_filledCube_near δ x hx
      have hm : planarDistanceWithin x p.1 (12 * planarContourSize δ) :=
        planarDistanceWithin_mono hdist (by omega)
      exact ⟨p, hp, by simpa [Nat.cast_mul] using planarDistanceWithin_to_bound hm⟩
    · intro x hx y hy
      have h := planarContourRegion_diameter δ x hx y hy
      simpa [Nat.cast_mul] using planarDistanceWithin_to_bound h

end TiltedIsing.Impl.Ising

end
