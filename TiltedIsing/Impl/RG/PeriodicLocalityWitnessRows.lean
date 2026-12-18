-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityWallTransport

/-! # Rows contributing to the deterministic periodic witness

See the proof of Lemma 4.10 [`lem:periodic-locality`]. These identities expose the existing witness without
introducing a new enlargement or a chosen fundamental cell.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable
local instance g101PeriodicLocalityWitnessRowsEq1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance g101PeriodicLocalityWitnessRowsEq2 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Forgetting the finiteness proof recovers the actual stack enlargement. -/
theorem mem_periodicFootprintWitness {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (L R : ℝ) (hR : 2 ≤ R)
    (t : PeriodicTile n Θ₁ Θ₂) :
    t ∈ periodicFootprintWitness φ D L R hR ↔
      t ∈ periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
        (periodicFootprintPattern φ D)
        (periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D)) L R := by
  simp only [periodicFootprintWitness, Set.Finite.mem_toFinset]

/-- The existing deterministic witness always contains its footprint. -/
theorem periodicFootprintPattern_subset_witness {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (L R : ℝ) (hR : 2 ≤ R) :
    periodicFootprintPattern φ D ⊆ periodicFootprintWitness φ D L R hR := by
  intro t ht
  apply (mem_periodicFootprintWitness φ D L R hR t).mpr
  exact subset_periodicStackEnlargement n Θ₁ Θ₂ _ _ _ L hR
    (fun i J hi => (periodicFootprintPiece_rows φ _ i J hi).1) ht

/-- An empty row has no tube, regardless of the retained-length cutoff. -/
theorem projectedTube_eq_empty_of_length {n Θ₁ Θ₂ : ℕ+}
    (φ : Set (HexVertex × HexVertex)) (J : StraightRow) (R : ℝ) (hJ : J.length = 0) :
    projectedTube n Θ₁ Θ₂ φ J R = ∅ := by
  have hball : rowBallUnion J R = ∅ := by
    simp [rowBallUnion, triangularBallUnion, StraightRow.tiles, hJ]
  simp [projectedTube, straightTube, tilingClosure, hball, diagonalArea]

/-- Every active wall passing the long-row cutoff contributes its whole
projected tube to the existing deterministic witness. -/
theorem periodicWallTube_subset_witness {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (L R : ℝ) (hR : 2 ≤ R)
    (v : TransverseTorus n Θ₁ Θ₂) (hv : v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D)
    (d : Fin 2) (ha : footprintWallActive (periodicFootprintNeighborhood n Θ₁ Θ₂ D) v d)
    (hL : L ≤ ((φ.wallRow (footprintSquareLift v) d).length : ℝ)) :
    projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin) (φ.wallRow (footprintSquareLift v) d) R ⊆
      (periodicFootprintWitness φ D L R hR : Set _) := by
  let pieces := periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D)
  let i : ↥(periodicFootprintNeighborhood n Θ₁ Θ₂ D) ⊕
      (↥(periodicFootprintNeighborhood n Θ₁ Θ₂ D) × Fin 2) := .inr (⟨v, hv⟩, d)
  have hi : pieces i = .inr (φ.wallRow (footprintSquareLift v) d) := by
    simp [pieces, i, periodicFootprintPiece, ha]
  let j : ↥(retainedRows pieces L) :=
    ⟨i, (mem_retainedRows_iff_exists pieces L i).mpr ⟨_, hi, hL⟩⟩
  have hj : retainedRow pieces L j = φ.wallRow (footprintSquareLift v) d :=
    Sum.inr.inj ((retainedRow_piece pieces L j).symm.trans hi)
  intro t ht
  apply (mem_periodicFootprintWitness φ D L R hR t).mpr
  apply Or.inl
  exact Set.mem_iUnion.mpr ⟨j, hj.symm ▸ ht⟩

/-- Membership in a footprint witness is either original footprint membership
or membership in an active long complete-wall tube. Empty inactive rows do not contribute. -/
theorem mem_periodicFootprintWitness_iff_wallTube {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (L R : ℝ) (hR : 2 ≤ R)
    (t : PeriodicTile n Θ₁ Θ₂) :
    t ∈ periodicFootprintWitness φ D L R hR ↔
      t ∈ periodicFootprintPattern φ D ∨
        ∃ v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D, ∃ d : Fin 2,
          footprintWallActive (periodicFootprintNeighborhood n Θ₁ Θ₂ D) v d ∧
          L ≤ ((φ.wallRow (footprintSquareLift v) d).length : ℝ) ∧
          t ∈ projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
            (φ.wallRow (footprintSquareLift v) d) R := by
  constructor
  · intro ht
    have hh := (mem_periodicFootprintWitness φ D L R hR t).mp ht
    rcases hh with hh | hh
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hh
      have hp := retainedRow_piece
        (periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D)) L j
      have hl := retainedRow_length
        (periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D)) L j
      rcases hi : j.val with v | ⟨v, d⟩
      · simp [hi, periodicFootprintPiece] at hp
      · by_cases ha : footprintWallActive (periodicFootprintNeighborhood n Θ₁ Θ₂ D) v.val d
        · have hrow : retainedRow
              (periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D)) L j =
                φ.wallRow (footprintSquareLift v.val) d := by
            simpa only [hi, periodicFootprintPiece, if_pos ha, Sum.inr.injEq] using hp.symm
          exact Or.inr ⟨v.val, v.property, d, ha, hrow ▸ hl, hrow ▸ hj⟩
        · have hrow : (retainedRow
              (periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D)) L j).length = 0 := by
            have hrow : { φ.wallRow (footprintSquareLift v.val) d with length := 0 } =
                retainedRow (periodicFootprintPiece φ
                  (periodicFootprintNeighborhood n Θ₁ Θ₂ D)) L j := by
              simpa only [hi, periodicFootprintPiece, if_neg ha, Sum.inr.injEq] using hp
            exact congrArg StraightRow.length hrow.symm
          rw [projectedTube_eq_empty_of_length _ _ R hrow] at hj
          exact False.elim hj
    · exact Or.inl (Finset.sdiff_subset hh)
  · rintro (ht | ⟨v, hv, d, ha, hl, ht⟩)
    · exact periodicFootprintPattern_subset_witness φ D L R hR ht
    · exact periodicWallTube_subset_witness φ D L R hR v hv d ha hl ht

end
end TiltedIsing.Impl.RG
