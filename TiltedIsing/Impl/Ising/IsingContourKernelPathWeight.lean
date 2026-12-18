-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourSimplePathBudget
public import TiltedIsing.Impl.Ising.ContourSpinComparison
public import TiltedIsing.Impl.Ising.ContourCollectionDeletion
import Mathlib.Tactic

/-! # Contour-kernel path estimate, conditional geometric version

The proof of Proposition 6.25 [`prop:ising-contour-kernel`]. The finite gases, normalization, spin reconstruction, switching comparison,
and weighted simple-path sum are all constructed in the imported modules.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising
open TiltedIsing.Impl.Lozenge
open MatchingCylinder
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The nonnegative source Boltzmann activity, as a gas activity. -/
def contourBoltzmannActivity {L : AddSubgroup TiltedIsing.Impl.Tetris.Cube}
    {height : CubeClass L → ℝ} (β : ℝ) (γ : Contour L height) : NNReal :=
  ⟨activity β γ, Real.exp_nonneg _⟩

/-- Conditional version of `prop:ising-contour-kernel#path-weight-bound`,
with the filling geometry as a hypothesis under a distinct name;
`IsingContourKernelPathWeightNode.lean` discharges it with `matchingSector_fillingRootGeometry`. Constants are uniform over matching sectors and periods. -/
theorem isingContourKernel_pathWeightBound_of_fillingGeometry (K : ℕ)
    (hgeometry : ∀ (n Θ₁ Θ₂ : ℕ+)
      (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)),
      HasFillingRootGeometry (L := contourSectorLattice n Θ₁ Θ₂ M)
        (height := contourSectorHeight n Θ₁ Θ₂ M) K) :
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
  obtain ⟨b, B, c, hb, hB, hc, h⟩ := isingSimplePathBudget_of_fillingGeometry K hgeometry
  refine ⟨b, B, c, hb, hB, hc, ?_⟩
  intro β hβ
  obtain ⟨κ, hκ, hκ', hh⟩ := h β hβ
  refine ⟨κ, hκ, hκ', ?_⟩
  intro n Θ₁ Θ₂ M S S' hS A reference
  refine ⟨contourWindowTV_le_unionComponent hS _ _ reference A, ?_⟩
  exact hh n Θ₁ Θ₂ M S A {γ : S | γ.val ∉ S'}

end
end TiltedIsing.Impl.Ising
end

/-!
## `prop:ising-contour-kernel#path-weight-bound (conditional helper)`

```lean
theorem isingContourKernel_pathWeightBound_of_fillingGeometry (K: ℕ)
 (hgeometry: ∀ (n Θ₁ Θ₂ : ℕ+)
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)),
 HasFillingRootGeometry (L := contourSectorLattice n Θ₁ Θ₂ M)
 (height := contourSectorHeight n Θ₁ Θ₂ M) K):
 ∃ β₀ B c: ℝ, 0 < β₀ ∧ 0 < B ∧ 0 < c ∧
 ∀ β : ℝ, β₀ ≤ β → ∃ κβ : ℝ, 0 ≤ κβ ∧ κβ < 1 / 2 ∧
 ∀ (n Θ₁ Θ₂ : ℕ+) (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (S S' : Finset (MatchingSectorContour n Θ₁ Θ₂ M)), S' ⊆ S →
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

* Geometric hypothesis: `K` and `hgeometry`, exactly as for the filling-budget helper.
* Large β and contraction: `β₀ ≤ β`, `0 ≤ κβ`, `κβ < 1 / 2`.
* Every matching cylinder and sector: `n Θ₁ Θ₂ M`, using the infinite carrier.
* Finite nested allowed families: `S S'` and `S' ⊆ S`; the finite normalizers are proved finite by `finiteLaw`.
* Common activities: `z := contourBoltzmannActivity β`, shared by π and ρ.
* Common reference spins and finite cube window: `reference` and `A`.
* Actual spin TV bound: the first conjunct uses `contourWindowTV`; its events are filling-parity spin events.
* Union component from the observation window to removed types: `removedComponentEvent … (contourWindowTypes A)`; reachability is in the graph of the sampled union.
* Simple alternating path weight: `simpleContourPathLevel`; the tuple predicate includes distinct vertices, successive incompatibility, same-color compatibility, an initial filling meeting A and a removed endpoint.
* Specified path probability: the separate compiled `ContourGas.coloredCollectionDeletion` bounds any prescribed two-color collections by their product activities.
* Exponential mass weights: `contourPathActivity` at every vertex, with a = β/8; `contourContinuationWeight_eq_activityProduct` verifies the path product.
* Path summation and bound: the final two conjuncts prove summability and `B * A.card * exp(-c*β)/(1-κβ)`.
* Uniform constants: β₀, B, c and κβ precede every period, sector, allowed family, window and reference.
* Status: Conditional helper only; no unconditional source node is claimed.

-/

/-!

### Approach

Use quotient cubes by the actual matching period lattice and retain the
three plaquette orientations. Prove degree ≤ 18 and reuse
`Combinatorics.rootedConnectedSetCount`. Count injectively by supports,
then bound every finite partial sum before taking the infinite real sum.
The threshold 1000 and ancestor contraction are independent of all sectors.
For fillings, count roots in quotient boxes; this gives
`6 * (2*K+1)^3 * exp(-β/2)` from linear-distance filling geometry.
For paths, construct ordered tuples and sum the unrestricted transfer walks,
then restrict to simple alternating paths. Prove normalization of the finite
hard-core gases, transport the switching proof to arbitrary symmetric
compatibility, and reconstruct actual window spins from filling parity and
the common reference. Collection deletion supplies the two-color prescribed
path activity estimate.
-/
