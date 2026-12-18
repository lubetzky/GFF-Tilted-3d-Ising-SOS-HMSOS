-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.RestrictedGasTransport
public import TiltedIsing.Impl.Ising.ClusterConvergence
public import TiltedIsing.Impl.Ising.RestrictedGasTranslationCovariance
public import TiltedIsing.External.RootedPolymerConvergence
import Mathlib

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.RGExternalDraft
open Filter
open scoped symmDiff

/-- Finite cutoffs inherit the area and symmetric-difference estimates from the rooted estimate:
mask the common-carrier Ursell term by the admitted finite-height image. -/
theorem clusterPotentialAtCutoff_bounds_of_anchored
    {C X : Type*} [Countable C] [DecidableEq X]
    (term : C → ℝ) (touches : C → X → Bool) (reserveExponent : C → NNReal)
    (admitted : ℕ → C → Bool) (ε : ℝ)
    (hAnchored : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |term c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε)
    (N : ℕ) :
    (∀ A : Finset X,
      |clusterPotentialAtCutoff term touches admitted A N| ≤ ε * A.card) ∧
    (∀ A B : Finset X,
      |clusterPotentialAtCutoff term touches admitted A N -
        clusterPotentialAtCutoff term touches admitted B N| ≤
          ε * (A ∆ B).card) := by
  classical
  let masked : C → ℝ := fun c => if admitted N c = true then term c else 0
  have hMaskedAnchored : ∀ x : X,
      Summable (fun c => if touches c x = true then
        |masked c| * Real.exp (reserveExponent c : ℝ) else 0) ∧
      (∑' c, if touches c x = true then
        |masked c| * Real.exp (reserveExponent c : ℝ) else 0) ≤ ε := by
    intro x
    let f : C → ℝ := fun c => if touches c x = true then
      |masked c| * Real.exp (reserveExponent c : ℝ) else 0
    let g : C → ℝ := fun c => if touches c x = true then
      |term c| * Real.exp (reserveExponent c : ℝ) else 0
    have hnonneg : ∀ c, 0 ≤ f c := by
      intro c
      dsimp [f]
      split_ifs <;> positivity
    have hle : ∀ c, f c ≤ g c := by
      intro c
      by_cases ha : admitted N c = true
      · simp [f, g, masked, ha]
      · simp [f, g, masked, ha]
        positivity
    have hs : Summable f := Summable.of_nonneg_of_le hnonneg hle (hAnchored x).1
    exact ⟨hs, (hs.tsum_le_tsum hle (hAnchored x).1).trans (hAnchored x).2⟩
  have hCluster := matchingSectorClusterConvergence_of_anchored
    masked touches reserveExponent ε hMaskedAnchored
  have hFinite := isingRestrictedGas_finiteBounds_of_clusterConvergence
    masked touches reserveExponent (clusterPotential masked touches) ε
    hCluster hMaskedAnchored (by intro A; rfl)
  have hCutoff : ∀ A : Finset X,
      clusterPotentialAtCutoff term touches admitted A N = clusterPotential masked touches A := by
    intro A
    simp only [clusterPotentialAtCutoff, clusterPotential]
    congr 1
    apply tsum_congr
    intro c
    by_cases ha : admitted N c = true
    · by_cases hm : ClusterMeetsSupport touches c A <;> simp [masked, ha, hm]
    · by_cases hm : ClusterMeetsSupport touches c A <;> simp [masked, ha, hm]
  refine ⟨?_, ?_⟩
  · intro A
    rw [hCutoff A]
    exact hFinite.1 A
  · intro A B
    rw [hCutoff A, hCutoff B]
    exact hFinite.2 A B

/-- The common-carrier restricted-gas step, with the finite-cylinder cluster results
transported to the quotient contour carrier (§6.6.1 [`sec:ising-bubbles`]).

Statement
Verbatim Lean statement:

```lean
theorem st_ising_restricted_gas (hP: RootedPolymerConvergenceInput):
 ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
 ∀ β : ℝ, β₀ ≤ β →
 ∀ {n Θ₁ Θ₂ : ℕ+}
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hM: M ∈ gammaCompatible n Θ₁ Θ₂)
 [DecidableEq (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))],
 (∀ A: Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
 (|clusterPotential (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches A| ≤ C * Real.exp (-c * β) * A.card) ∧
 ∀ B, |clusterPotential (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches A -
 clusterPotential (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches B| ≤
 C * Real.exp (-c * β) * (A ∆ B).card) ∧
 (∀ A: Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
 ∀ N: ℕ,
 |clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M) A N -
 clusterPotential (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches A| ≤
 C * Real.exp (-c * β) * Real.exp
 (-(β / 24) * matchingSectorInterfaceBoundaryDistance A
 (matchingSectorUrsellTupleBoundary M N)) * A.card) ∧
 (∀ A: Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
 Tendsto (fun N => clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M) A N)
 atTop (nhds (clusterPotential (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches A))) ∧
 (∀ A: Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
 ∀ v: Cube,
 clusterPotential (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches
 (A.map (matchingSectorPlaquetteTranslation M v).toEmbedding) =
 clusterPotential (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches A) ∧
 (∀ N: ℕ, ∀ I: ErasureInterface n Θ₁ Θ₂ N,
 (oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I =
 clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
 matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M)
 (oneSheetInterfaceMatchingCylinderFiniteInterface
 n Θ₁ Θ₂ N I M hM).support N) ∧
 oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I ≤ 0 ∧
 |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I| ≤
 C * Real.exp (-c * β) *
 (oneSheetInterfaceMatchingCylinderFiniteInterface
 n Θ₁ Θ₂ N I M hM).support.card ∧
 ∀ I' : ErasureInterface n Θ₁ Θ₂ N,
 |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I -
 oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I'| ≤
 C * Real.exp (-c * β) *
 ((oneSheetInterfaceMatchingCylinderFiniteInterface
 n Θ₁ Θ₂ N I M hM).support
 ∆ (oneSheetInterfaceMatchingCylinderFiniteInterface
 n Θ₁ Θ₂ N I' M hM).support).card)
```

* Sufficiently large inverse temperature: `β₀` and `hβ`.
* Periodic physical sector: `n`, `Θ₁`, `Θ₂`, `M`, and `hM`.
* Absolute cluster convergence: `hCluster` in the proof, for every finite support.
* Quarter-mass rooted estimate: `hAnchored` in the proof, transported from
 `ising_anchored_clusters_summable`.
* Interface-dependent cluster formula: `hU` and `isingNormalizedCorrection_eq_commonCutoffPotential`.
* Area and symmetric-difference bounds: the first two components of each finite/infinite estimate.
* Finite-cutoff boundary tail, exhaustion limit, and all-translation covariance (including
 vertical nonperiod shifts): the next three components.
* Source finite-volume logarithm: the final component identifies it with the cutoff potential and
 gives its area and symmetric-difference estimates.
* The energy area is the cardinality of the canonical quotient plaquette support `F.support`.
-/
theorem st_ising_restricted_gas (hP : RootedPolymerConvergenceInput) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ {n Θ₁ Θ₂ : ℕ+}
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          [DecidableEq (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))],
          (∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
            (|clusterPotential (matchingSectorUrsellTupleTerm β)
              matchingSectorUrsellTupleTouches A| ≤ C * Real.exp (-c * β) * A.card) ∧
            ∀ B, |clusterPotential (matchingSectorUrsellTupleTerm β)
              matchingSectorUrsellTupleTouches A -
                clusterPotential (matchingSectorUrsellTupleTerm β)
                  matchingSectorUrsellTupleTouches B| ≤
              C * Real.exp (-c * β) * (A ∆ B).card) ∧
          (∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
            ∀ N : ℕ,
              |clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
                  matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M) A N -
                clusterPotential (matchingSectorUrsellTupleTerm β)
                  matchingSectorUrsellTupleTouches A| ≤
                C * Real.exp (-c * β) * Real.exp
                  (-(β / 24) * matchingSectorInterfaceBoundaryDistance A
                    (matchingSectorUrsellTupleBoundary M N)) * A.card) ∧
          (∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
            Tendsto (fun N => clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
              matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M) A N)
              atTop (nhds (clusterPotential (matchingSectorUrsellTupleTerm β)
                matchingSectorUrsellTupleTouches A))) ∧
          (∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
            ∀ v : Cube,
              clusterPotential (matchingSectorUrsellTupleTerm β)
                matchingSectorUrsellTupleTouches
                (A.map (matchingSectorPlaquetteTranslation M v).toEmbedding) =
              clusterPotential (matchingSectorUrsellTupleTerm β)
                matchingSectorUrsellTupleTouches A) ∧
          (∀ N : ℕ, ∀ I : ErasureInterface n Θ₁ Θ₂ N,
            (oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I =
              clusterPotentialAtCutoff (matchingSectorUrsellTupleTerm β)
                matchingSectorUrsellTupleTouches (matchingSectorUrsellTupleAdmitted M)
                (oneSheetInterfaceMatchingCylinderFiniteInterface
                  n Θ₁ Θ₂ N I M hM).support N) ∧
            oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I ≤ 0 ∧
            |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I| ≤
              C * Real.exp (-c * β) *
                (oneSheetInterfaceMatchingCylinderFiniteInterface
                  n Θ₁ Θ₂ N I M hM).support.card ∧
            ∀ I' : ErasureInterface n Θ₁ Θ₂ N,
              |oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I -
                oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ N I'| ≤
                C * Real.exp (-c * β) *
                  ((oneSheetInterfaceMatchingCylinderFiniteInterface
                      n Θ₁ Θ₂ N I M hM).support
                    ∆ (oneSheetInterfaceMatchingCylinderFiniteInterface
                      n Θ₁ Θ₂ N I' M hM).support).card) := by
  classical
  obtain ⟨C, c, βA, hC, hc, hβA, hAnchoredRaw⟩ :=
    matchingSectorAnchoredClusters_of_ising hP
  obtain ⟨βC, hβC, hClusterRaw⟩ := ising_cluster_convergence hP
  obtain ⟨βU, hβU, hURaw⟩ := ising_U_clusters_summable hP
  let β₀ := max βA (max βC βU)
  refine ⟨C, c, β₀, hC, hc, ?_, ?_⟩
  · dsimp [β₀]
    positivity
  · intro β hβ n Θ₁ Θ₂ M hM instDecidableEq
    letI : DecidableEq (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :=
      instDecidableEq
    have hβA' : βA ≤ β := le_trans (le_max_left _ _) hβ
    have hβrest : max βC βU ≤ β := le_trans (le_max_right _ _) hβ
    have hβC' : βC ≤ β := le_trans (le_max_left _ _) hβrest
    have hβU' : βU ≤ β := le_trans (le_max_right _ _) hβrest
    have hβnonneg : 0 ≤ β := le_trans (le_of_lt hβA) hβA'
    let term : MatchingSectorUrsellTuple n Θ₁ Θ₂ M → ℝ :=
      matchingSectorUrsellTupleTerm β
    let touches : MatchingSectorUrsellTuple n Θ₁ Θ₂ M →
        Plaquette (contourSectorLattice n Θ₁ Θ₂ M) → Bool :=
      matchingSectorUrsellTupleTouches
    let reserve : MatchingSectorUrsellTuple n Θ₁ Θ₂ M → NNReal :=
      matchingSectorUrsellTupleReserveExponent β hβnonneg
    have hAnchored : ∀ x : Plaquette (contourSectorLattice n Θ₁ Θ₂ M),
        Summable (fun K => if touches K x = true then
          |term K| * Real.exp (reserve K : ℝ) else 0) ∧
        (∑' K, if touches K x = true then
          |term K| * Real.exp (reserve K : ℝ) else 0) ≤ C * Real.exp (-c * β) := by
      intro x
      simpa [term, touches, reserve, matchingSectorUrsellTupleReserveExponent] using
        hAnchoredRaw β hβA' M hM x
    have hCluster : ∀ A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)),
        Summable (fun K => if ClusterMeetsSupport touches K A then term K else 0) ∧
        Summable (fun K => if ClusterMeetsSupport touches K A then |term K| else 0) :=
      matchingSectorClusterConvergence_of_anchored term touches reserve
        (C * Real.exp (-c * β)) hAnchored
    have hCommon (A : Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M))) :=
      matchingSectorRestrictedGas_assembled_of_clusterInputs M hM β C c hβnonneg A
        (clusterPotential term touches) (by simpa [term, touches] using hCluster)
        (by simpa [term, touches, reserve] using hAnchored)
        (by intro S; rfl)
    have hBounds := matchingSectorRestrictedGas_assembled_of_clusterInputs
      M hM β C c hβnonneg ∅ (clusterPotential term touches)
      (by simpa [term, touches] using hCluster)
      (by simpa [term, touches, reserve] using hAnchored)
      (by intro S; rfl)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A
      exact ⟨by simpa [term, touches] using hBounds.1 A,
        by intro B; simpa [term, touches] using hBounds.2.1 A B⟩
    · intro A N
      simpa [term, touches] using (hCommon A).2.2.1 N
    · intro A
      simpa [term, touches] using (hCommon A).2.2.2.1
    · intro A v
      simpa [term, touches] using
        matchingSectorUrsellPotential_translationCovariant_allTranslations M β A v
    · intro N I
      let F := oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I M hM
      have hU := (hURaw β hβU' n Θ₁ Θ₂ N I).2
      have hsourceConv := hClusterRaw β hβC' n Θ₁ Θ₂ N
      have hAbs : Summable (clusterSummandAbs contoursIncompatible
          (isingPhysicalWeightComplex β n Θ₁ Θ₂ N)) := hsourceConv.2.2.1
      have hCorr := isingNormalizedCorrection_eq_commonCutoffPotential
        N β I M hM hU hAbs
      have hCutoffBounds := clusterPotentialAtCutoff_bounds_of_anchored
        term touches reserve (matchingSectorUrsellTupleAdmitted M) (C * Real.exp (-c * β))
        hAnchored N
      have hGas := oneSheetNormalizedLogCorrection_nonpos β n Θ₁ Θ₂ N I
        (oneSheetErasurePartitionFunction_pos β n Θ₁ Θ₂ N I)
        (closedContourPartitionFunction_pos β n Θ₁ Θ₂ N)
      refine ⟨?_, hGas, ?_, ?_⟩
      · simpa [F, term, touches] using hCorr
      · rw [hCorr]
        simpa [F, term, touches] using hCutoffBounds.1 F.support
      · intro I'
        let F' := oneSheetInterfaceMatchingCylinderFiniteInterface n Θ₁ Θ₂ N I' M hM
        have hCorr' := isingNormalizedCorrection_eq_commonCutoffPotential
          N β I' M hM (hURaw β hβU' n Θ₁ Θ₂ N I').2 hAbs
        rw [hCorr, hCorr']
        simpa [F, F', term, touches] using hCutoffBounds.2 F.support F'.support

end TiltedIsing.Impl.Ising

end
