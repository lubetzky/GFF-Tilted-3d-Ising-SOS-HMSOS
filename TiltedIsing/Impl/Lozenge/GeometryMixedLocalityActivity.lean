-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPlanarColumnRecovery
public import TiltedIsing.Impl.Lozenge.GeometryActivityShiftEquivalence
public import TiltedIsing.Impl.Lozenge.GeometryFootprintShift

/-!
# Activity determined by the reference footprint

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]. A common connected
projected pattern fixes the reference columns up to a common diagonal
translation. The resulting equivalences of actual constrained preimages
preserve every energy and therefore their Boltzmann sum.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

theorem hmsosLocalMonotonicity_of_monotone3 (σ : Cube → Bool) (hm : Monotone3 σ) :
    HMSOSLocalMonotonicity σ := by
  have h (i : Fin 3) : AntitoneIn i σ := by
    intro c
    cases hc : σ (stepCube c i)
    · simp
    · have hh := hm (stepCube c i) i hc
      have hs : stepCube c i - TiltedIsing.unitVec i = c := by
        fin_cases i <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
      rw [hs] at hh
      simp [hh]
  exact ⟨h 0, h 1⟩

theorem PlanarFootprintReference.height_localMonotonicity (φ : PlanarFootprintReference) :
    HMSOSLocalMonotonicity (sosSpin (TiltedIsing.columnHeight φ.spin)) := by
  have he : sosSpin (TiltedIsing.columnHeight φ.spin) = φ.spin := by
    funext c
    exact (footprintStack_graph φ.spin φ.monotone (φ.ends 2) (c.1, c.2.1) c.2.2).symm
  rw [he]
  exact hmsosLocalMonotonicity_of_monotone3 φ.spin φ.monotone

theorem diagonalShiftHeight_localMonotonicity (k : ℤ) (h : Square → ℤ)
    (hm : HMSOSLocalMonotonicity (sosSpin h)) :
    HMSOSLocalMonotonicity (sosSpin (diagonalShiftHeight k h)) := by
  rw [← diagonalShiftSpin_sosSpin]
  have hstep (c : Cube) (i : Fin 3) :
      stepCube c i + (k, k, k) = stepCube (c + (k, k, k)) i := by
    fin_cases i <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord, Prod.add_def] <;> ring
  constructor
  · intro c
    simpa only [diagonalShiftSpin, hstep] using hm.1 (c + (k, k, k))
  · intro c
    simpa only [diagonalShiftSpin, hstep] using hm.2 (c + (k, k, k))

/-- Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]: in two monotone
references containing the same connected projected pattern, all candidate
footprints have the same charges up to one common diagonal shift, the
same activities, the same support sizes, and the same good/bad status.
The cutoff B is arbitrary, hence includes the fixed history budget. -/
theorem mixedLocality_activity (φ ψ : PlanarFootprintReference) (β : ℝ)
    (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) :
    ∃ k : ℤ, ∀ D : Finset Square, footprintStackPattern φ.spin D ⊆ P →
      (∀ x ∈ footprintStackNeighborhood D,
        TiltedIsing.columnHeight ψ.spin (x + (k, k)) = TiltedIsing.columnHeight φ.spin x + k) ∧
      hmsosDefectActivity φ β D = hmsosDefectActivity ψ β (diagonalShiftSupport (-k) D) ∧
      (diagonalShiftSupport (-k) D).card = D.card ∧
      (footprintStackPattern ψ.spin (diagonalShiftSupport (-k) D)).card =
        (footprintStackPattern φ.spin D).card ∧
      (∀ B : ℝ,
        ((footprintStackPattern ψ.spin (diagonalShiftSupport (-k) D)).card : ℝ) <
          B * (diagonalShiftSupport (-k) D).card ↔
        ((footprintStackPattern φ.spin D).card : ℝ) < B * D.card) := by
  obtain ⟨k, hk⟩ := commonPattern_columnRecovery φ ψ P hφ hψ hconn
  refine ⟨k, ?_⟩
  intro D hDP
  have hheight (x : Square) (hx : x ∈ footprintStackNeighborhood D) :
      TiltedIsing.columnHeight ψ.spin (x + (k, k)) = TiltedIsing.columnHeight φ.spin x + k := by
    apply (hk x ?_).1
    apply (mem_mixedCandidateColumns φ P x).mpr
    exact hDP (planarFootprintDot_mem φ.spin D hx)
  have hshift (y : Square) (hy : y ∈ footprintStackNeighborhood (diagonalShiftSupport (-k) D)) :
      TiltedIsing.columnHeight ψ.spin y =
        TiltedIsing.columnHeight φ.spin (y + (-k, -k)) - -k := by
    have hx := (mem_footprintStackNeighborhood_shift (-k) D y).mp hy
    have hh := hheight (y + (-k, -k)) hx
    have he : y + (-k, -k) + (k, k) = y := by ext <;> simp
    simpa only [he, sub_neg_eq_add] using hh
  have hlocal : ∀ y ∈ nbhd1 (diagonalShiftSupport (-k) D : Set Square),
      diagonalShiftHeight (-k) (TiltedIsing.columnHeight φ.spin) y =
        TiltedIsing.columnHeight ψ.spin y := by
    intro y hy
    apply (hshift y ?_).symm
    rw [← Finset.mem_coe, footprintStackNeighborhood_coe]
    change sqStarDistToSet y (diagonalShiftSupport (-k) D : Set Square) ≤ 2
    exact (show sqStarDistToSet y (diagonalShiftSupport (-k) D : Set Square) ≤ 1 from hy).trans
      (by norm_num)
  have hcount (E : ℕ) :
      (HMSOSOneStepPreimages (TiltedIsing.columnHeight φ.spin) D E).ncard =
        (HMSOSOneStepPreimages (TiltedIsing.columnHeight ψ.spin)
          (diagonalShiftSupport (-k) D) E).ncard := by
    exact (hmsosPreimageCount_shift (-k) _ D E).trans
      (hmsosPreimageCount_eq_of_local_eq _ _ _ E hlocal
        (diagonalShiftHeight_localMonotonicity (-k) _ φ.height_localMonotonicity)
        ψ.height_localMonotonicity)
  have hactivity : hmsosDefectActivity φ β D =
      hmsosDefectActivity ψ β (diagonalShiftSupport (-k) D) := by
    unfold hmsosDefectActivity
    apply tsum_congr
    intro E
    rw [hcount E]
  have hcard : (footprintStackPattern ψ.spin (diagonalShiftSupport (-k) D)).card =
      (footprintStackPattern φ.spin D).card := by
    rw [footprintStackPattern_card ψ.spin ψ.monotone ψ.ends,
      footprintStackPattern_card φ.spin φ.monotone φ.ends,
      ← footprintStackBonds_card_eq_plaquettes ψ.spin
        (footprintStack_graph ψ.spin ψ.monotone (ψ.ends 2)),
      ← footprintStackBonds_card_eq_plaquettes φ.spin
        (footprintStack_graph φ.spin φ.monotone (φ.ends 2))]
    exact footprintStackBonds_card_eq_of_shifted_columns φ.spin ψ.spin (-k) D hshift
  refine ⟨hheight, hactivity, diagonalShiftSupport_card (-k) D, hcard, ?_⟩
  intro B
  rw [hcard, diagonalShiftSupport_card]

end
end TiltedIsing.Impl.Lozenge

/-!
## `st:mixed-locality-activity`

```lean
theorem mixedLocality_activity (φ ψ : PlanarFootprintReference) (β : ℝ)
    (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) :
    ∃ k : ℤ, ∀ D : Finset Square, footprintStackPattern φ.spin D ⊆ P →
      (∀ x ∈ footprintStackNeighborhood D,
        TiltedIsing.columnHeight ψ.spin (x + (k, k)) = TiltedIsing.columnHeight φ.spin x + k) ∧
      hmsosDefectActivity φ β D = hmsosDefectActivity ψ β (diagonalShiftSupport (-k) D) ∧
      (diagonalShiftSupport (-k) D).card = D.card ∧
      (footprintStackPattern ψ.spin (diagonalShiftSupport (-k) D)).card =
        (footprintStackPattern φ.spin D).card ∧
      (∀ B : ℝ,
        ((footprintStackPattern ψ.spin (diagonalShiftSupport (-k) D)).card : ℝ) <
          B * (diagonalShiftSupport (-k) D).card ↔
        ((footprintStackPattern φ.spin D).card : ℝ) < B * D.card)
```

* Reference monotone surfaces and their tilings: `φ ψ : PlanarFootprintReference`.
* Finite connected common projected pattern: `P`, `hφ`, `hψ`, and `hconn`.
* Every candidate support with footprint in P: `∀ D`, followed by
  `footprintStackPattern φ.spin D ⊆ P`. The result also covers disconnected
  supports, without requiring an additional hypothesis.
* One common ambiguity of the lift: `∃ k : ℤ`, shared by all candidate supports.
* Reference columns and relative charges on D‡: the first conclusion gives
  their actual heights at transverse coordinates `x + (k,k)`.
* Activity determined by the footprint: equality of `hmsosDefectActivity`
  for the two references, after the common transverse shift.
* Support size |D|: `(diagonalShiftSupport (-k) D).card = D.card`.
* Footprint size: the following equality of `footprintStackPattern` cardinalities.
* Good/bad status: the final equivalence for every cutoff B; taking its
  negation gives the bad clause including equality, and historyBudget β
  gives the source's fixed-scale test.
* No extra proof-ingredient premise: both actual preimage equivalences,
  excess invariance, lift propagation, and size comparison are proved here
  or in the imported owned modules.
* Scope: the `PlanarFootprintReference` carrier; no torus clause is claimed.
-/
