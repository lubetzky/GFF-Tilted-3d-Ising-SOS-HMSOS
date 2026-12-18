-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedPeriodicClasses

/-! # Simultaneous periodic classes for every positive period

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. The actual positive physical
periods already distinguish the three honeycomb neighbors. Thus the
orientation count needs no additional lower bound on the systole.
The geometric torus and its tiles are exactly the carriers.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
attribute [local instance] Classical.propDecidable
local instance uniformClassesTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance uniformClassesVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Orientation selection is exact on all positive physical periods. -/
theorem periodicOrientedTiles_tilePattern_positive (n Θ₁ Θ₂ : ℕ+)
    (o : Fin 3) (T : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicOrientedTiles o (periodicTilePattern n Θ₁ Θ₂ T) =
      periodicTilePattern n Θ₁ Θ₂ (T.filter fun q => q.2 = o) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨heT, heo⟩ := Finset.mem_filter.mp he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp heT
    have hn : quotientNeighbor (diagonalLattice n Θ₁ Θ₂) q.1 q.2 =
        quotientNeighbor (diagonalLattice n Θ₁ Θ₂) q.1 o := heo
    have hqo := quotientNeighbor_injective_positive n Θ₁ Θ₂ q.1 hn
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hqo⟩, rfl⟩
  · intro he
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hqT, hqo⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q, hqT, rfl⟩, ?_⟩
    change quotientNeighbor _ q.1 q.2 = quotientNeighbor _ q.1 o
    rw [hqo]

/-- Decoding cannot increase the exceptional selection count. -/
theorem periodicOrientedTiles_tilePattern_card_le_positive (n Θ₁ Θ₂ : ℕ+)
    (o : Fin 3) (T : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (periodicOrientedTiles o (periodicTilePattern n Θ₁ Θ₂ T)).card ≤
      (T.filter fun q => q.2 = o).card := by
  rw [periodicOrientedTiles_tilePattern_positive n Θ₁ Θ₂]
  exact Finset.card_image_le

/-- The fixed-class exceptional budget without a systole premise. -/
theorem PeriodicMixedWitnessCounts.fixedExceptional_positive {ι : Type*} [Fintype ι]
    {n Θ₁ Θ₂ : ℕ+} {C R L B : ℝ} {φ : Set (HexVertex × HexVertex)}
    {T W : Finset (PeriodicTile n Θ₁ Θ₂)} {pieces : ι → StackCoverPiece}
    (h : PeriodicMixedWitnessCounts n Θ₁ Θ₂ C R L B φ T W pieces)
    (hbudget : 0 ≤ C * R ^ 2 / L * T.card) :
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
  exact_mod_cast periodicOrientedTiles_tilePattern_card_le_positive n Θ₁ Θ₂ (sixTubeClassPair i).2 (U i)

/-- The source simultaneous six-class presentation on every physical torus. -/
theorem periodicMixedSixClass_uniform :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (R L B d : ℝ) (hR : 2 ≤ R),
      C * R ^ 2 ≤ L → C * L ≤ B →
      ∀ (ι : Type*) [Fintype ι] (D : ι → Finset (TransverseTorus n Θ₁ Θ₂)),
      (∀ j, PeriodicSupportConnected (D j)) →
      Pairwise (fun i j => Disjoint (D i) (D j)) →
      ∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
      P = Finset.univ.biUnion (fun j => periodicEnlargedFootprint φ (D j) B L R hR) →
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      periodicMixedGoodMass φ D B ≤ d * P.card →
      (∑ j, ((periodicFootprintPattern φ (D j)).card : ℝ)) ≤ 25 * P.card ∧
      ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ P,
        ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R
          (d + C * L / B) (C * R ^ 2 / L) P.card root,
          p.tiles = periodicTilePattern n Θ₁ Θ₂ P := by
  classical
  obtain ⟨C₀,hC₀,hwitness⟩ := periodicMixedWitnessCounts_of_scales
  let C := 25 * C₀ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₀C : C₀ ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro n Θ₁ Θ₂ φ R L B d hR hL hB ι _ D hD hsep P hP hconn hgood
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := (mul_pos hC (sq_pos_of_pos hRp)).trans_le hL
  have hBp : 0 < B := (mul_pos hC hLp).trans_le hB
  have hL₀ : C₀ * R ^ 2 ≤ L := (mul_le_mul_of_nonneg_right hC₀C (sq_nonneg _)).trans hL
  have hB₀ : C₀ * L ≤ B := (mul_le_mul_of_nonneg_right hC₀C hLp.le).trans hB
  let T := fun j => periodicFootprintPattern φ (D j)
  let pieces := fun j => periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ (D j))
  let W := fun j => periodicFootprintWitness φ (D j) L R hR
  have hw (j : ι) (hj : periodicFootprintBad φ B (D j)) :
      PeriodicMixedWitnessCounts n Θ₁ Θ₂ C₀ R L B
        (surfacePlaquetteImage φ.spin) (T j) (W j) (pieces j) :=
    hwitness n Θ₁ Θ₂ R L B hR hL₀ hB₀ φ (D j) (hD j).1 hj
  have hTφ (j : ι) : (T j : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
    rw [show (T j : Set _) = periodicFootprintTiles φ (D j) from periodicFootprintPattern_coe φ (D j)]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨surfacePlaquetteEdge φ.spin q, ⟨q, rfl⟩, rfl⟩
  have hTP (j : ι) : T j ⊆ P := by
    intro q hq
    rw [hP]
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_univ _, ?_⟩
    dsimp [periodicEnlargedFootprint]
    split_ifs with hj
    · exact (hw j hj).contains hq
    · exact hq
  have hmass := periodicFootprintPattern_sum_card_le φ D hsep P hTP
  refine ⟨hmass, ?_⟩
  intro root hroot
  let U := fun j i => if periodicFootprintBad φ B (D j) then
    projectedTubeClassTiles n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
      (retainedRow (pieces j) L) (sixTubeClassPair i) R else ∅
  let E := fun j => if periodicFootprintBad φ B (D j) then
    periodicRowRemainder n Θ₁ Θ₂ (T j) (pieces j) L else T j
  let Z := fun j i => if periodicFootprintBad φ B (D j) then
    projectedTubeClassCenters n Θ₁ Θ₂ (retainedRow (pieces j) L) (sixTubeClassPair i) else ∅
  have hdecomp (j : ι) : periodicEnlargedFootprint φ (D j) B L R hR =
      (Finset.univ.biUnion (U j)) ∪ E j := by
    by_cases hj : periodicFootprintBad φ B (D j)
    · apply Finset.coe_injective
      simp only [periodicEnlargedFootprint, hj, ite_true, U, E]
      rw [(hw j hj).construction, periodicStackEnlargement_class_decomposition]
      simp only [Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true]
    · simp [periodicEnlargedFootprint, U, E, hj, T]
  have hPE : P = (Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => U j i) ∪
      Finset.univ.biUnion E := by
    rw [hP]
    ext q
    simp only [hdecomp, Finset.mem_biUnion, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj | hj⟩
      · obtain ⟨i, hi⟩ := hj
        exact Or.inl ⟨i, j, hi⟩
      · exact Or.inr ⟨j, hj⟩
    · rintro (⟨i, j, hij⟩ | ⟨j, hj⟩)
      · exact ⟨j, Or.inl ⟨i, hij⟩⟩
      · exact ⟨j, Or.inr hj⟩
  have hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
    intro q hq
    rw [hP] at hq
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hq
    by_cases hb : periodicFootprintBad φ B (D j)
    · exact (hw j hb).in_tiling (by simpa [periodicEnlargedFootprint, hb] using hj)
    · exact hTφ j (show q ∈ T j from by simpa only [periodicEnlargedFootprint, hb, ite_false] using hj)
  have hclosure (j : ι) (i : Fin 6) : periodicPatternSupport n Θ₁ Θ₂ (U j i) =
      quotientTilingClosureSupport n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
        (flatTorusBallUnion n Θ₁ Θ₂ (Z j i : Set _) R) := by
    by_cases hj : periodicFootprintBad φ B (D j)
    · simp only [U, Z, hj, ite_true]
      exact (periodicTilePattern_support n Θ₁ Θ₂ _).symm.trans
        (projectedTubeClass_support n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
          (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
          φ.matching φ.matching_agreement _ _ R)
    · ext v
      simp [U, Z, hj, periodicPatternSupport, flatTorusBallUnion,
        mem_quotientTilingClosureSupport, tilingClosure, diagonalArea]
  have hclosureAll (i : Fin 6) : periodicPatternSupport n Θ₁ Θ₂
      (Finset.univ.biUnion fun j => U j i) =
      quotientTilingClosureSupport n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
        (flatTorusBallUnion n Θ₁ Θ₂ (Finset.univ.biUnion (fun j => Z j i) : Set _) R) := by
    have hs := markedPatternSupport_biUnion n Θ₁ Θ₂ (fun j => periodicTilePattern n Θ₁ Θ₂ (U j i))
    have hp : periodicTilePattern n Θ₁ Θ₂ (Finset.univ.biUnion fun j => U j i) =
        Finset.univ.biUnion (fun j => periodicTilePattern n Θ₁ Θ₂ (U j i)) := Finset.biUnion_image
    rw [← periodicTilePattern_support, hp, hs]
    simp only [periodicTilePattern_support, hclosure]
    rw [flatTorusBallUnion_finite_biUnion, quotientTilingClosureSupport_finite_iUnion]
  have hE (j : ι) : ((E j).card : ℝ) ≤
      (if periodicFootprintBad φ B (D j) then (0 : ℝ) else ((T j).card : ℝ)) + C₀ * L / B * (T j).card := by
    by_cases hj : periodicFootprintBad φ B (D j)
    · simpa only [E, hj, ite_true, zero_add] using (hw j hj).remainder_size
    · simp only [E, hj, ite_false]
      exact le_add_of_nonneg_right (by positivity)
  have hEAll : ((Finset.univ.biUnion E).card : ℝ) ≤ (d + C * L / B) * P.card := by
    calc
      _ ≤ ∑ j, ((E j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le (s := Finset.univ) (t := E)
      _ ≤ ∑ j, ((if periodicFootprintBad φ B (D j) then (0 : ℝ) else ((T j).card : ℝ)) + C₀ * L / B * (T j).card) :=
        Finset.sum_le_sum (fun j _ => hE j)
      _ = periodicMixedGoodMass φ D B + C₀ * L / B * ∑ j, ((T j).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      _ ≤ d * P.card + C₀ * L / B * (25 * P.card) :=
        add_le_add hgood (mul_le_mul_of_nonneg_left hmass (by positivity))
      _ ≤ (d + C * L / B) * P.card := by
        have hh : 25 * C₀ * (L / B * P.card) ≤ C * (L / B * P.card) :=
          mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
        calc
          _ = d * P.card + (25 * C₀) * (L / B * P.card) := by ring
          _ ≤ d * P.card + C * (L / B * P.card) := add_le_add le_rfl hh
          _ = _ := by ring
  have hX (j : ι) : (∑ i : Fin 6, ((periodicOrientedTiles (sixTubeClassPair i).2
      (periodicTilePattern n Θ₁ Θ₂ (U j i))).card : ℝ)) ≤ C₀ * R ^ 2 / L * (T j).card := by
    by_cases hj : periodicFootprintBad φ B (D j)
    · simpa only [U, hj, ite_true] using (hw j hj).fixedExceptional_positive (by positivity)
    · simp only [U, hj, ite_false, periodicTilePattern, Finset.image_empty, periodicOrientedTiles,
        Finset.filter_empty, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero]
      positivity
  have hXAll : (∑ i : Fin 6, ((periodicOrientedTiles (sixTubeClassPair i).2
      (periodicTilePattern n Θ₁ Θ₂ (Finset.univ.biUnion fun j => U j i))).card : ℝ)) ≤
      C * R ^ 2 / L * P.card := by
    have hp (i : Fin 6) : periodicTilePattern n Θ₁ Θ₂ (Finset.univ.biUnion fun j => U j i) =
        Finset.univ.biUnion (fun j => periodicTilePattern n Θ₁ Θ₂ (U j i)) := Finset.biUnion_image
    simp_rw [hp]
    apply (markedClassExceptional_bound_of_sizeSum n Θ₁ Θ₂
      (fun j i => periodicTilePattern n Θ₁ Θ₂ (U j i)) (fun i => (sixTubeClassPair i).2)
      (fun j => (T j).card) (C₀ * R ^ 2 / L) 25 P.card (by positivity) hX hmass).trans
    have : 25 * C₀ ≤ C := by dsimp [C]; linarith
    calc
      25 * (C₀ * R ^ 2 / L) * P.card = (25 * C₀) * (R ^ 2 / L * P.card) := by ring
      _ ≤ C * (R ^ 2 / L * P.card) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  refine ⟨periodicPresentation_of_classes (surfacePlaquetteImage φ.spin)
    (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
    φ.matching φ.matching_agreement P (Finset.univ.biUnion E)
    (fun i => Finset.univ.biUnion fun j => U j i)
    (fun i => Finset.univ.biUnion fun j => Z j i) (fun i => (sixTubeClassPair i).2)
    hPE hPφ hconn hclosureAll hEAll hXAll root hroot, rfl⟩

end
end TiltedIsing.Impl.Lozenge
