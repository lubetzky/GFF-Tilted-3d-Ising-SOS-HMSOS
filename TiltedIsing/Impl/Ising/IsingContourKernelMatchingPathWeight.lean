-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.IsingContourKernelPathWeightNode
public import TiltedIsing.Impl.Ising.MatchingCylinderCarrierEquiv

/-! # The path bound on the matching-cylinder contour carrier

See the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. Families are the finite-support contours.
The exact carrier equivalence transports their law, fillings and mass;
all path weights and the window event are evaluated after that identification.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Lozenge MatchingCylinder
noncomputable section
open scoped Classical

/-- The path-weight node on the carrier of the unconditional cylinder budgets. -/
theorem isingContourKernel_pathWeightBound_matchingCylinder :
    ∃ β₀ B c : ℝ, 0 < β₀ ∧ 0 < B ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ κβ : ℝ, 0 ≤ κβ ∧ κβ < 1 / 2 ∧
        ∀ (n Θ₁ Θ₂ : ℕ+) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (C C' : Finset (MatchingCylinderContour (M.lift_of_injective
            (quotientNeighbor_injective_positive n Θ₁ Θ₂)))), C' ⊆ C →
          let S := C.image (matchingCylinderContourEquiv n Θ₁ Θ₂ M).symm
          let S' := C'.image (matchingCylinderContourEquiv n Θ₁ Θ₂ M).symm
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
  obtain ⟨β₀,B,c,hβ₀,hB,hc,h⟩ := isingContourKernel_pathWeightBound
  refine ⟨β₀,B,c,hβ₀,hB,hc,?_⟩
  intro β hβ
  obtain ⟨κ,hκ,hκ',hb⟩ := h β hβ
  refine ⟨κ,hκ,hκ',?_⟩
  intro n Θ₁ Θ₂ M C C' hC
  exact hb n Θ₁ Θ₂ M _ _ (Finset.image_subset_image hC)

end
end TiltedIsing.Impl.Ising
end

/-!
## `prop:ising-contour-kernel#path-weight-bound`

```lean
theorem isingContourKernel_pathWeightBound_matchingCylinder:
 ∃ β₀ B c: ℝ, 0 < β₀ ∧ 0 < B ∧ 0 < c ∧
 ∀ β : ℝ, β₀ ≤ β → ∃ κβ : ℝ, 0 ≤ κβ ∧ κβ < 1 / 2 ∧
 ∀ (n Θ₁ Θ₂ : ℕ+) (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (C C' : Finset (MatchingCylinderContour (M.lift_of_injective
 (quotientNeighbor_injective_positive n Θ₁ Θ₂)))), C' ⊆ C →
 let S := C.image (matchingCylinderContourEquiv n Θ₁ Θ₂ M).symm
 let S' := C'.image (matchingCylinderContourEquiv n Θ₁ Θ₂ M).symm
 ∀ (A: Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)))
 (reference: CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool),
 let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
 (contourSectorHeight n Θ₁ Θ₂ M)
 let z := contourBoltzmannActivity β
 let π := ContourGas.finiteLaw (G := G) z S
 let ρ := ContourGas.finiteLaw (G := G) z S'
 (contourWindowTV π ρ reference A ≤
 ∑' p: ContourGas.GasAllowedPair (G := G) (S: Set (MatchingSectorContour n Θ₁ Θ₂ M)) (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M)),
 if ContourGas.removedComponentEvent (G := G) (S: Set (MatchingSectorContour n Θ₁ Θ₂ M))
 (S' : Set (MatchingSectorContour n Θ₁ Θ₂ M)) (contourWindowTypes A) p then
 ContourGas.pairProbability π ρ p else 0) ∧
 (Summable (simpleContourPathLevel β S A {γ : S | γ.val ∉ S'})) ∧
 (∑' j, simpleContourPathLevel β S A {γ : S | γ.val ∉ S'} j) ≤
 B * (A.card: ℝ) * Real.exp (-c * β) / (1 - κβ)
```

* Absolute constants and threshold: β₀,B,c precede every sector and family.
* Sufficiently large beta and contraction: β₀ ≤ β, 0 ≤ κβ < 1/2.
* Every infinite matching cylinder and sector: n,Θ₁,Θ₂,M.
* Allowed finite families on the carrier: C,C', with C' ⊆ C.
* Exact identification of those families: S,S', images under the inverse
 of matchingCylinderContourEquiv, a proved equivalence preserving filling and mass.
* Common activities and reference spins: z and reference in both laws.
* Every finite cube window: A.
* Total variation bounded by the removed-component connection probability:
 first conclusion conjunct (the two laws on the identified families).
* Weighted simple alternating path series: Summable and the final tsum inequality.
* Uniform bound: B |A| exp(-c beta)/(1-κβ), with no geometric premise.
* Registered ancestor/filling nodes: the isingAncestorBudget/isingFillingBudget
 in MatchingCylinderBudgets. The renamed support-carrier companion is not the node.
-/
