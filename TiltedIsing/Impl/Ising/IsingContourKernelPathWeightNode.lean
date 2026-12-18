-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingContourKernelPathWeight
public import TiltedIsing.Impl.Ising.MatchingSectorFillingBridge

/-! # Uniform contour-kernel path bound

The proof of Proposition 6.25 [`prop:ising-contour-kernel`], on every infinite matching cylinder.
The zero-end/finite-support bridge discharges the geometric premise of
the previously compiled support-carrier path estimate.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Lozenge MatchingCylinder
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The source path-weight node, with no filling-geometry premise. -/
theorem isingContourKernel_pathWeightBound :
    ∃ β₀ B c : ℝ, 0 < β₀ ∧ 0 < B ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ κβ : ℝ, 0 ≤ κβ ∧ κβ < 1 / 2 ∧
        ∀ (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (S S' : Finset (MatchingSectorContour n Θ₁ Θ₂ M)), S' ⊆ S →
          ∀ (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
            (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
          let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M)
          let z := contourBoltzmannActivity β
          let π := ContourGas.finiteLaw (G := G) z S
          let ρ := ContourGas.finiteLaw (G := G) z S'
          (contourWindowTV π ρ reference A ≤
            ∑' p : ContourGas.GasAllowedPair (G := G) (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)) (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M)),
              if ContourGas.removedComponentEvent (G := G) (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
                  (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M)) (contourWindowTypes A) p then
                ContourGas.pairProbability π ρ p else 0) ∧
          (Summable (simpleContourPathLevel β S A {γ : S | γ.val ∉ S'})) ∧
          (∑' j, simpleContourPathLevel β S A {γ : S | γ.val ∉ S'} j) ≤
            B * (A.card : ℝ) * Real.exp (-c * β) / (1 - κβ) := by
  exact isingContourKernel_pathWeightBound_of_fillingGeometry 5
    matchingSector_fillingRootGeometry

end
end TiltedIsing.Impl.Ising
end

/-!
## `prop:ising-contour-kernel#path-weight-bound`

```lean
theorem isingContourKernel_pathWeightBound :
    ∃ β₀ B c : ℝ, 0 < β₀ ∧ 0 < B ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ κβ : ℝ, 0 ≤ κβ ∧ κβ < 1 / 2 ∧
        ∀ (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (S S' : Finset (MatchingSectorContour n Θ₁ Θ₂ M)), S' ⊆ S →
          ∀ (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
            (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
          let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
            (contourSectorHeight n Θ₁ Θ₂ M)
          let z := contourBoltzmannActivity β
          let π := ContourGas.finiteLaw (G := G) z S
          let ρ := ContourGas.finiteLaw (G := G) z S'
          (contourWindowTV π ρ reference A ≤
            ∑' p : ContourGas.GasAllowedPair (G := G) (S : Set (MatchingSectorContour n Θ₁ Θ₂ M)) (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M)),
              if ContourGas.removedComponentEvent (G := G) (S : Set (MatchingSectorContour n Θ₁ Θ₂ M))
                  (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M)) (contourWindowTypes A) p then
                ContourGas.pairProbability π ρ p else 0) ∧
          (Summable (simpleContourPathLevel β S A {γ : S | γ.val ∉ S'})) ∧
          (∑' j, simpleContourPathLevel β S A {γ : S | γ.val ∉ S'} j) ≤
            B * (A.card : ℝ) * Real.exp (-c * β) / (1 - κβ)
```

* Sufficiently large inverse temperature: `∃ β₀`, `0 < β₀`, `β₀ ≤ β`.
* Absolute exponential constants: `B,c` and their positivity precede all geometric data.
* Uniform contraction: `∃ κβ`, `0 ≤ κβ`, `κβ < 1/2`, before every cylinder and sector.
* All infinite matching cylinders and auxiliary sectors: `n Θ₁ Θ₂ M`, with no height cutoff.
* Nested finite allowed families: `S S'`, `S' ⊆ S`.
* Common activities: the same `z := contourBoltzmannActivity β` in both `finiteLaw` terms.
* Every finite cube window: `A`; common reference spins: `reference`.
* Total variation controlled by a union component meeting the window and removed types:
  the first conjunct, with `contourWindowTypes A` and `removedComponentEvent`.
* Weighted simple alternating paths: `simpleContourPathLevel`; its definition includes both
  starting colors, distinct vertices, compatibility within each color, and removed endpoint.
* The full infinite path sum exists: `Summable` in the second conjunct.
* Source upper bound: the final inequality `B * A.card * exp(-c*β)/(1-κβ)`.
* No geometric proof ingredient is a premise: `matchingSector_fillingRootGeometry`
  transfers the filling geometry without changing contour mass or filling.
-/
