-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedPresentation

/-! # Periodic class budgets without a radius-to-systole restriction

The proof of Proposition 3.12 [`prop:mixed-envelopes`] only uses containment, class budgets
and the deterministic enlargement. Those estimates hold also when the
tubes wrap, as the source notes in the proof of Proposition 3.10 [`prop:periodic-witness`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
attribute [local instance] Classical.propDecidable
local instance mixedPeriodicCountsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Only the numerical and containment fields used by simultaneous classes. -/
structure PeriodicMixedWitnessCounts {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (C R L B : ℝ) (φ : Set (HexVertex × HexVertex))
    (T W : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece) : Prop where
  construction : (W : Set _) = periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R
  contains : T ⊆ W
  in_tiling : (W : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ
  remainder_size : ((periodicRowRemainder n Θ₁ Θ₂ T pieces L).card : ℝ) ≤ C * L / B * T.card
  exceptional_counts : (∑ p : Fin 3 × Fin 3,
    ({q ∈ (projectedTubeClassTiles n Θ₁ Θ₂ φ (retainedRow pieces L) p R : Set (PeriodicTile n Θ₁ Θ₂)) |
      q.2 = p.2}.encard : ENNReal)) ≤ ENNReal.ofReal (C * R ^ 2 / L * T.card)

/-- Apply the quotient cover count directly, without importing
an area-diameter or radius-to-systole hypothesis into these estimates. -/
theorem periodicMixedWitnessCounts_of_scales :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Θ₁ Θ₂ : ℕ+) (R L B : ℝ) (hR : 2 ≤ R),
      C * R ^ 2 ≤ L → C * L ≤ B →
      ∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (D : Finset (TransverseTorus n Θ₁ Θ₂)), D.Nonempty →
      B * D.card ≤ (periodicFootprintPattern φ D).card →
      PeriodicMixedWitnessCounts n Θ₁ Θ₂ C R L B (surfacePlaquetteImage φ.spin)
        (periodicFootprintPattern φ D) (periodicFootprintWitness φ D L R hR)
        (periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D)) := by
  obtain ⟨C,hC,hcount⟩ := periodicStackEnlargement_countBounds 75 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro n Θ₁ Θ₂ R L B hR hL hB φ D hD hmass
  let S := periodicFootprintNeighborhood n Θ₁ Θ₂ D
  let pieces := periodicFootprintPiece φ S
  let T := periodicFootprintPattern φ D
  let W := periodicFootprintWitness φ D L R hR
  have hcover : T = Finset.univ.biUnion fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i) := by
    apply Finset.coe_injective
    exact (periodicFootprintPattern_coe φ D).trans (periodicFootprintPiece_cover φ D)
  have hrows := periodicFootprintPiece_rows φ S
  have hpc : (Fintype.card (↥S ⊕ (↥S × Fin 2)) : ℝ) ≤ 75 * D.card := by
    exact_mod_cast (periodicWitness_footprintStackCover n Θ₁ Θ₂ φ D).2.2.1
  have hmult : ∀ q ∈ T,
      ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ 75 := by
    intro q _
    have hh : ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ 1 := by
      exact_mod_cast periodicFootprintPiece_multiplicity φ S q
    linarith
  have hm : (1 : ℝ) ≤ D.card := by exact_mod_cast hD.card_pos
  obtain ⟨_,hX,hE⟩ := hcount n Θ₁ Θ₂ R L B D.card hR hL hB hm
    (↥S ⊕ (↥S × Fin 2)) (surfacePlaquetteImage φ.spin)
    (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2 T pieces
    hcover hpc hmult (fun i J hi => (hrows i J hi).1)
    (fun i _ J hi => (hrows i J hi).2) hmass
  have hW : (W : Set _) = periodicStackEnlargement n Θ₁ Θ₂
      (surfacePlaquetteImage φ.spin) T pieces L R := Set.Finite.coe_toFinset _
  have hTφ : (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
    rw [show (T : Set _) = periodicFootprintTiles φ D from periodicFootprintPattern_coe φ D]
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨surfacePlaquetteEdge φ.spin q,⟨q,rfl⟩,rfl⟩
  refine ⟨hW,?_,?_,hE,hX⟩
  · intro q hq
    rw [← Finset.mem_coe,hW]
    exact subset_periodicStackEnlargement n Θ₁ Θ₂ _ T pieces L hR
      (fun i J hi => (hrows i J hi).1) hq
  · rw [hW]
    exact periodicStackEnlargement_subset_tiling n Θ₁ Θ₂ _ T pieces L R hTφ

/-- Convert the direction-labelled count to the existing unordered pattern count. -/
theorem PeriodicMixedWitnessCounts.fixedExceptional {ι : Type*} [Fintype ι]
    {n Θ₁ Θ₂ : ℕ+} {C R L B : ℝ} {φ : Set (HexVertex × HexVertex)}
    {T W : Finset (PeriodicTile n Θ₁ Θ₂)} {pieces : ι → StackCoverPiece}
    (h : PeriodicMixedWitnessCounts n Θ₁ Θ₂ C R L B φ T W pieces)
    (hsys : 2 < flatTorusSystole n Θ₁ Θ₂) (hbudget : 0 ≤ C * R ^ 2 / L * T.card) :
    (∑ i : Fin 6, ((periodicOrientedTiles (sixTubeClassPair i).2
      (periodicTilePattern n Θ₁ Θ₂ (projectedTubeClassTiles n Θ₁ Θ₂ φ
        (retainedRow pieces L) (sixTubeClassPair i) R))).card : ℝ)) ≤
      C * R ^ 2 / L * T.card := by
  classical
  let U := fun i : Fin 6 => projectedTubeClassTiles n Θ₁ Θ₂ φ
    (retainedRow pieces L) (sixTubeClassPair i) R
  let f : Fin 3 × Fin 3 → ENNReal := fun p =>
    ({q ∈ (projectedTubeClassTiles n Θ₁ Θ₂ φ (retainedRow pieces L) p R : Set (PeriodicTile n Θ₁ Θ₂)) |
      q.2 = p.2}.encard : ENNReal)
  have hfdiag : ∀ a, f (a, a) = 0 := by
    intro a
    simp [f, projectedTubeClassTiles, tubeClass_diagonal_empty]
  have hf (i : Fin 6) : f (sixTubeClassPair i) =
      (((U i).filter fun q => q.2 = (sixTubeClassPair i).2).card : ENNReal) := by
    dsimp [f]
    have heq : {q ∈ (U i : Set (PeriodicTile n Θ₁ Θ₂)) | q.2 = (sixTubeClassPair i).2} =
        (((U i).filter fun q => q.2 = (sixTubeClassPair i).2) : Set _) := by ext q; simp
    rw [show projectedTubeClassTiles n Θ₁ Θ₂ φ (retainedRow pieces L) (sixTubeClassPair i) R = U i from rfl,
      heq, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  let X : ℝ := ∑ i : Fin 6, (((U i).filter fun q => q.2 = (sixTubeClassPair i).2).card : ℝ)
  have hXcast : ENNReal.ofReal X = ∑ p, f p := by
    rw [← sum_sixTubeClassPair f hfdiag]
    dsimp [X]
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
    simp only [hf, ENNReal.ofReal_natCast]
  have hX : X ≤ C * R ^ 2 / L * T.card := by
    have hh : ENNReal.ofReal X ≤ ENNReal.ofReal (C * R ^ 2 / L * T.card) := by
      rw [hXcast]
      exact h.exceptional_counts
    exact (ENNReal.ofReal_le_ofReal_iff hbudget).mp hh
  apply le_trans _ hX
  apply Finset.sum_le_sum
  intro i _
  exact_mod_cast periodicOrientedTiles_tilePattern_card_le n Θ₁ Θ₂ hsys (sixTubeClassPair i).2 (U i)

end
end TiltedIsing.Impl.Lozenge
