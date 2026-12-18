-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryClosure

/-!
# Class unions of straight tubes

The classes in the proof of Proposition 3.6 [`prop:stack-witness`] group rows by their orientation and exceptional
orientation, retaining the existing honeycomb edges and geometric ball unions.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open MeasureTheory Set

/-- Tiling closure commutes with a countable union, as used for the finite class cores
in the proof of Proposition 3.6 [`prop:stack-witness`]. Positive-area intersection is essential to this statement. -/
theorem tilingClosure_iUnion {ι : Sort*} [Countable ι]
    (φ : Set (HexVertex × HexVertex)) (A : ι → Set DiagonalPoint) :
    tilingClosure φ (⋃ i, A i) = ⋃ i, tilingClosure φ (A i) := by
  classical
  ext e
  simp only [tilingClosure, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨he, hpos⟩
    by_contra hn
    have hz : ∀ i, diagonalArea (lozengeRegion e ∩ A i) = 0 := by
      intro i
      have hi : ¬ 0 < diagonalArea (lozengeRegion e ∩ A i) := by
        intro hi
        exact hn ⟨i, he, hi⟩
      exact le_antisymm (not_lt.mp hi) bot_le
    let μ : Measure DiagonalPoint := ENNReal.ofReal (1 / Real.sqrt 3) • volume
    have hz' : ∀ i, μ (lozengeRegion e ∩ A i) = 0 := by
      simpa only [μ, Measure.smul_apply, smul_eq_mul, diagonalArea] using hz
    have hu := measure_iUnion_null hz'
    rw [← Set.inter_iUnion] at hu
    have : diagonalArea (lozengeRegion e ∩ ⋃ i, A i) = 0 := by
      simpa only [μ, Measure.smul_apply, smul_eq_mul, diagonalArea] using hu
    exact (ne_of_gt hpos) this
  · rintro ⟨i, he, hi⟩
    refine ⟨he, hi.trans_le ?_⟩
    unfold diagonalArea
    gcongr
    exact Set.subset_iUnion A i

/-- The ordered orientation pair used to group the tubes in the proof of Proposition 3.6 [`prop:stack-witness`]. -/
def rowClass (J : StraightRow) : Fin 3 × Fin 3 :=
  (J.orientation, rowExceptionalOrientation J.orientation J.direction)

/-- The geometric core of one class, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
noncomputable def tubeClassCore {ι : Type*} (rows : ι → StraightRow)
    (K : Finset ι) (p : Fin 3 × Fin 3) (R : ℝ) : Set DiagonalPoint :=
  ⋃ j ∈ K, ⋃ (_ : rowClass (rows j) = p), rowBallUnion (rows j) R

/-- The corresponding class of tiling tubes, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
noncomputable def tubeClass {ι : Type*} (φ : Set (HexVertex × HexVertex))
    (rows : ι → StraightRow) (K : Finset ι) (p : Fin 3 × Fin 3) (R : ℝ) :
    Set (HexVertex × HexVertex) :=
  ⋃ j ∈ K, ⋃ (_ : rowClass (rows j) = p), straightTube φ (rows j) R

/-- A class union is exactly the tiling closure of its core, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem tubeClass_eq_tilingClosure {ι : Type*} [Countable ι]
    (φ : Set (HexVertex × HexVertex)) (rows : ι → StraightRow)
    (K : Finset ι) (p : Fin 3 × Fin 3) (R : ℝ) :
    tubeClass φ rows K p R = tilingClosure φ (tubeClassCore rows K p R) := by
  simp only [tubeClass, tubeClassCore, tilingClosure_iUnion, straightTube]

/-- Class exceptional tiles are covered by the exceptional tiles of their constituent
tubes. This inclusion does not impose any overlap multiplicity bound, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem exceptionalClass_subset {ι : Type*} (φ : Set (HexVertex × HexVertex))
    (rows : ι → StraightRow) (K : Finset ι) (p : Fin 3 × Fin 3) (R : ℝ) :
    {e ∈ tubeClass φ rows K p R | edgeOrientation e.1 e.2 = p.2} ⊆
      ⋃ j ∈ K, ⋃ (_ : rowClass (rows j) = p), exceptionalTubeTiles φ (rows j) R := by
  rintro e ⟨he, ho⟩
  simp only [tubeClass, Set.mem_iUnion] at he
  obtain ⟨j, hj, hp, he⟩ := he
  simp only [Set.mem_iUnion]
  refine ⟨j, hj, hp, he, ?_⟩
  have hb := congrArg Prod.snd hp
  exact ho.trans hb.symm

/-- Counting exceptional tiles after grouping by classes costs no multiplicity factor,
the proof of Proposition 3.6 [`prop:stack-witness`]. Each row occurs in exactly one class, even when the tubes overlap. -/
theorem exceptionalClasses_le_sum {ι : Type*} [DecidableEq ι]
    (φ : Set (HexVertex × HexVertex)) (rows : ι → StraightRow) (K : Finset ι) (R : ℝ) :
    (∑ p : Fin 3 × Fin 3,
      (({e ∈ tubeClass φ rows K p R | edgeOrientation e.1 e.2 = p.2}.encard : ℕ∞) : ENNReal)) ≤
      ∑ j ∈ K, ((exceptionalTubeTiles φ (rows j) R).encard : ENNReal) := by
  classical
  have hp : ∀ p : Fin 3 × Fin 3,
      (({e ∈ tubeClass φ rows K p R | edgeOrientation e.1 e.2 = p.2}.encard : ℕ∞) : ENNReal) ≤
        ∑ j ∈ K, if rowClass (rows j) = p then
          ((exceptionalTubeTiles φ (rows j) R).encard : ENNReal) else 0 := by
    intro p
    let S : ι → Set (HexVertex × HexVertex) := fun j =>
      if rowClass (rows j) = p then exceptionalTubeTiles φ (rows j) R else ∅
    have hsub : {e ∈ tubeClass φ rows K p R | edgeOrientation e.1 e.2 = p.2} ⊆
        ⋃ j ∈ K, S j := by
      intro e he
      have he' := exceptionalClass_subset φ rows K p R he
      simp only [Set.mem_iUnion] at he'
      obtain ⟨j, hj, hp, he⟩ := he'
      exact Set.mem_iUnion₂.mpr ⟨j, hj, by simpa [S, hp] using he⟩
    have hcard := (Set.encard_mono hsub).trans (K.set_encard_biUnion_le S)
    have hcast :
        (({e ∈ tubeClass φ rows K p R | edgeOrientation e.1 e.2 = p.2}.encard : ℕ∞) : ENNReal) ≤
          ∑ j ∈ K, ((S j).encard : ENNReal) := by
      have h := ENat.toENNReal_mono hcard
      change ENat.toENNRealRingHom _ ≤ ENat.toENNRealRingHom _ at h
      simpa only [map_sum, ENat.toENNRealRingHom_apply] using h
    simpa only [S, apply_ite Set.encard, Set.encard_empty, ENat.toENNReal_zero,
      apply_ite ENat.toENNReal] using hcast
  calc
    _ ≤ ∑ p : Fin 3 × Fin 3, ∑ j ∈ K, if rowClass (rows j) = p then
        ((exceptionalTubeTiles φ (rows j) R).encard : ENNReal) else 0 :=
      Finset.sum_le_sum fun p _ => hp p
    _ = _ := by rw [Finset.sum_comm]; simp

/-- The absolute quadratic exceptional bound survives arbitrary overlaps of all tubes,
the proof of Proposition 3.6 [`prop:stack-witness`]. This is the unnormalized counting ingredient for the stack witness. -/
theorem exceptionalClasses_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ → ∀ rows : ι → StraightRow,
      (∀ j, ((rows j).tiles : Set _) ⊆ φ) →
      (∑ p : Fin 3 × Fin 3,
        (({e ∈ tubeClass φ rows Finset.univ p R | edgeOrientation e.1 e.2 = p.2}.encard : ℕ∞) : ENNReal)) ≤
        ENNReal.ofReal (C * R ^ 2) * Fintype.card ι := by
  classical
  obtain ⟨C, hC, hb⟩ := straightTube_bound
  refine ⟨C, hC, ?_⟩
  intro R hR ι _ φ hφ rows hrows
  apply (exceptionalClasses_le_sum φ rows Finset.univ R).trans
  calc
    _ ≤ ∑ j : ι, ENNReal.ofReal (C * R ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨b, rfl, h, _⟩ := hb R hR (rows j) φ hφ (hrows j)
      exact h
    _ = _ := by simp [mul_comm]

end TiltedIsing.Impl.Lozenge
