-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.OneSheetNodes
public import TiltedIsing.Impl.Ising.RestrictedGasNode
public import TiltedIsing.Impl.Ising.ClusterConvergence
import Mathlib

/-!
# The one-sheet contour proposition

This module combines the finite-cylinder gas identity with the restricted-gas estimates and
infinite-height limit (the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft
open Filter
open scoped symmDiff

/-- **Statement — `prop:ising-one-sheet-contours`** (Proposition 6.23 [`prop:ising-one-sheet-contours`]).

Verbatim Lean statement:

```lean
theorem prop_ising_one_sheet_contours (hP : RootedPolymerConvergenceInput) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          [DecidableEq (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))],
          ∀ I I' : ErasureInterface n Θ₁ Θ₂ N,
            (oneSheetErasurePartitionFunction β n Θ₁ Θ₂ N I =
              interfaceCompatibleContourPartitionFunction β n Θ₁ Θ₂ N I) ∧
            Summable (clusterSummandAbs contoursIncompatible
              (isingPhysicalWeightComplex β n Θ₁ Θ₂ N)) ∧
            oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I ≤ 0 ∧
            |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I| ≤
              C * Real.exp (-c * β) *
                (oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM).support.card ∧
            |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I -
              oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I'| ≤
              C * Real.exp (-c * β) *
                ((oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM).support ∆
                  (oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I' M hM).support).card ∧
            (∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
              |clusterPotential (matchingSectorUrsellTupleTerm β)
                  matchingSectorUrsellTupleTouches A| ≤
                  C * Real.exp (-c * β) * A.card) ∧
            (∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
              ∀ N' : ℕ,
                |clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
                    matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M)
                    A N' -
                  clusterPotential (matchingSectorUrsellTupleTerm β)
                    matchingSectorUrsellTupleTouches A| ≤
                  C * Real.exp (-c * β) * Real.exp
                    (-(β / 24) * matchingSectorInterfaceBoundaryDistance A
                      (matchingSectorUrsellTupleBoundary M N')) * A.card) ∧
            (∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
              Tendsto (fun N' => clusterPotentialAtCutoff
                (matchingSectorUrsellTupleTerm β) matchingSectorUrsellTupleTouches
                (matchingSectorUrsellTupleAdmitted M) A N') atTop
                (nhds (clusterPotential (matchingSectorUrsellTupleTerm β)
                  matchingSectorUrsellTupleTouches A))) ∧
            (∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
              ∀ v : Cube, v ∈ contourSectorLattice n Θ₁ Θ₂ M →
                clusterPotential (matchingSectorUrsellTupleTerm β)
                    matchingSectorUrsellTupleTouches
                    (A.map (matchingSectorPlaquetteTranslation M v).toEmbedding) =
                  clusterPotential (matchingSectorUrsellTupleTerm β)
                    matchingSectorUrsellTupleTouches A)
```

Source correspondence:
* The R1 cluster input: `hP` (the frozen `RootedPolymerConvergenceInput`).
* Sufficiently large inverse temperature and `εβ ≤ C exp(-cβ)`: `β₀`, `β`, `C`, and `c`.
* Periods and finite cylinder: `n`, `Θ₁`, `Θ₂`, and `N`.
* A fixed periodic finite-area interface: `M`, `hM`, and `I` / `I'`.
* `Ξ⁽¹⁾(I) = Ξ_compatible(I)`: the first finite-cylinder conjunct.
* Absolute convergence of the finite cluster series: `Summable clusterSummandAbs` and the
  source Ursell formula in the next conjuncts.
* `U ≤ 0` and `|U(I)| ≤ εβ A(I)`: the finite correction sign and the canonical
  matching-cylinder interface support cardinality.
* `|U(I)-U(I')| ≤ εβ |I xor I'|`: the symmetric difference of the canonical interface supports.
* Translation-covariant infinite-height limit: the `Tendsto` and period-translation clauses.
* The boundary-distance error: the cutoff tail estimate in the last clause.

The display identity `eq:ising-one-sheet-gas` is also exposed separately as
`eq_ising_one_sheet_gas` in `OneSheetNodes.lean`. -/
theorem prop_ising_one_sheet_contours (hP : RootedPolymerConvergenceInput) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          [DecidableEq (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))],
          ∀ I I' : ErasureInterface n Θ₁ Θ₂ N,
            (oneSheetErasurePartitionFunction β n Θ₁ Θ₂ N I =
              interfaceCompatibleContourPartitionFunction β n Θ₁ Θ₂ N I) ∧
            Summable (clusterSummandAbs contoursIncompatible
              (isingPhysicalWeightComplex β n Θ₁ Θ₂ N)) ∧
            oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I ≤ 0 ∧
            |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I| ≤
              C * Real.exp (-c * β) *
                (oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM).support.card ∧
            |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I -
              oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I'| ≤
              C * Real.exp (-c * β) *
                ((oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM).support ∆
                  (oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I' M hM).support).card ∧
            (∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
              |clusterPotential (matchingSectorUrsellTupleTerm β)
                  matchingSectorUrsellTupleTouches A| ≤
                  C * Real.exp (-c * β) * A.card) ∧
            (∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
              ∀ N' : ℕ,
                |clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
                    matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M)
                    A N' -
                  clusterPotential (matchingSectorUrsellTupleTerm β)
                    matchingSectorUrsellTupleTouches A| ≤
                  C * Real.exp (-c * β) * Real.exp
                    (-(β / 24) * matchingSectorInterfaceBoundaryDistance A
                      (matchingSectorUrsellTupleBoundary M N')) * A.card) ∧
            (∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
              Tendsto (fun N' => clusterPotentialAtCutoff
                (matchingSectorUrsellTupleTerm β) matchingSectorUrsellTupleTouches
                (matchingSectorUrsellTupleAdmitted M) A N') atTop
                (nhds (clusterPotential (matchingSectorUrsellTupleTerm β)
                  matchingSectorUrsellTupleTouches A))) ∧
            (∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
              ∀ v : Cube, v ∈ contourSectorLattice n Θ₁ Θ₂ M →
                clusterPotential (matchingSectorUrsellTupleTerm β)
                    matchingSectorUrsellTupleTouches
                    (A.map (matchingSectorPlaquetteTranslation M v).toEmbedding) =
                  clusterPotential (matchingSectorUrsellTupleTerm β)
                    matchingSectorUrsellTupleTouches A) := by
  classical
  obtain ⟨C, c, βR, hC, hc, hβR, hRestricted⟩ := st_ising_restricted_gas hP
  obtain ⟨βC, hβC, hClusterRaw⟩ := ising_cluster_convergence hP
  refine ⟨C, c, max βR βC, hC, hc,
    lt_of_lt_of_le hβR (le_max_left _ _), ?_⟩
  intro β hβ n Θ₁ Θ₂ N M hM instDecidableEq I I'
  letI : DecidableEq (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) := instDecidableEq
  have hβR' : βR ≤ β := le_trans (le_max_left _ _) hβ
  have hβC' : βC ≤ β := le_trans (le_max_right _ _) hβ
  have hFinite := hRestricted β hβR' M hM
  have hCluster := hClusterRaw β hβC' n Θ₁ Θ₂ N
  have hFiniteI := hFinite.2.2.2.2 N I
  refine ⟨?_, hCluster.2.2.1, hFiniteI.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq_ising_one_sheet_gas β n Θ₁ Θ₂ N I
  · exact hFiniteI.2.2.1
  · exact hFiniteI.2.2.2 I'
  · intro A
    exact (hFinite.1 A).1
  · exact hFinite.2.1
  · exact hFinite.2.2.1
  · intro A v hv
    exact hFinite.2.2.2.1 A v

/-- **Statement — `eq:ising-U-size`** (eq. (6.39) [`eq:ising-U-size`]).

Verbatim Lean statement:

```lean
theorem eq_ising_U_size (hP : RootedPolymerConvergenceInput) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          (I : ErasureInterface n Θ₁ Θ₂ N),
            |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I| ≤
              C * Real.exp (-c * β) *
                (oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM).support.card
```

Source correspondence:
* Sufficiently large `β`: the existential `β₀` and bound `β₀ ≤ β`.
* Uniform constants: `C`, `c` are chosen before `β`, the periods, cutoff, and `I`.
* `U_{β,Λ}(I)`: `oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I`.
* `A(I)`: the cardinality of the canonical matching-cylinder support. Its `support_eq` field
  identifies this with the disagreement surface of the periodic reference configuration.
* The rooted cluster-expansion condition: `hP`. -/
theorem eq_ising_U_size (hP : RootedPolymerConvergenceInput) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          (I : ErasureInterface n Θ₁ Θ₂ N),
            |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I| ≤
              C * Real.exp (-c * β) *
                (oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM).support.card := by
  classical
  obtain ⟨C, c, β₀, hC, hc, hβ₀, hprop⟩ := prop_ising_one_sheet_contours hP
  refine ⟨C, c, β₀, hC, hc, hβ₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ N M hM I
  have h := hprop β hβ n Θ₁ Θ₂ N M hM I I
  exact h.2.2.2.1

end TiltedIsing.Impl.Ising

end
