-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedPresentation

/-!
# Simultaneous six classes of a mixed summand

The enlarged footprints and good mass are defined exactly by the proof of Proposition 3.12 [`prop:mixed-envelopes`]. No representation is part of this data.
The class construction in the proof of Proposition 3.12 [`prop:mixed-envelopes`] will use these actual patterns.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

/-- The source good/bad test counts actual footprint lozenges, not
endpoints or a cover with multiplicities (§3.1.4 [`sec:hmsos-rg-input`]). -/
def periodicFootprintBad {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (B : ℝ) (D : Finset (TransverseTorus n Θ₁ Θ₂)) : Prop :=
  B * D.card ≤ (periodicFootprintPattern φ D).card

/-- The mixed enlargement Qφ(D), §3.1.4 [`sec:hmsos-rg-input`]: a good footprint is
kept, and a bad footprint is replaced by its deterministic tube witness. -/
def periodicEnlargedFootprint {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (B L R : ℝ) (hR : 2 ≤ R) :
    Finset (PeriodicTile n Θ₁ Θ₂) :=
  if periodicFootprintBad φ B D then periodicFootprintWitness φ D L R hR
  else periodicFootprintPattern φ D

/-- q(𝒟), counting good footprint sizes with multiplicity as required
by the mixed-coefficient summand split (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
def periodicMixedGoodMass {ι : Type*} [Fintype ι] {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : ι → Finset (TransverseTorus n Θ₁ Θ₂)) (B : ℝ) : ℝ :=
  ∑ j, if periodicFootprintBad φ B (D j) then 0
    else ((periodicFootprintPattern φ (D j)).card : ℝ)

/-- The simultaneous construction, at arbitrary admissible geometric
scales. The only geometric input about each support is its source
connectedness; no class presentation or count is assumed. This helper
will be specialized to the history scales for the source node. -/
theorem periodicMixedSixClass_of_scales :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (R L B d : ℝ) (hR : 2 ≤ R),
      C * R ^ 2 ≤ L → C * L ≤ B →
      R ≤ c * flatTorusSystole n Θ₁ Θ₂ →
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
  obtain ⟨C₀, c₀, hC₀, hc₀, _, _, hwitness, _⟩ := periodicWitness 75 (by norm_num)
  let C := 25 * C₀ + 1
  let c := min c₀ (1 / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := lt_min hc₀ (by norm_num)
  have hC₀C : C₀ ≤ C := by dsimp [C]; linarith
  refine ⟨C, c, hC, hc, ?_⟩
  intro n Θ₁ Θ₂ φ R L B d hR hL hB hsys ι _ D hD hsep P hP hconn hgood
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := (mul_pos hC (sq_pos_of_pos hRp)).trans_le hL
  have hBp : 0 < B := (mul_pos hC hLp).trans_le hB
  have hL₀ : C₀ * R ^ 2 ≤ L := (mul_le_mul_of_nonneg_right hC₀C (sq_nonneg _)).trans hL
  have hB₀ : C₀ * L ≤ B := (mul_le_mul_of_nonneg_right hC₀C hLp.le).trans hB
  have hsys₀ : R ≤ c₀ * flatTorusSystole n Θ₁ Θ₂ := hsys.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (flatTorusSystole_pos n Θ₁ Θ₂).le)
  have hsys2 : 2 < flatTorusSystole n Θ₁ Θ₂ := by
    have hh := hsys.trans (mul_le_mul_of_nonneg_right
      (min_le_right c₀ (1 / 2)) (flatTorusSystole_pos n Θ₁ Θ₂).le)
    linarith
  let T := fun j => periodicFootprintPattern φ (D j)
  let pieces := fun j => periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ (D j))
  let W := fun j => periodicFootprintWitness φ (D j) L R hR
  have hw (j : ι) (hj : periodicFootprintBad φ B (D j)) :
      PeriodicStackWitnessConclusion n Θ₁ Θ₂ C₀ c₀ R L B
        (surfacePlaquetteImage φ.spin) (T j) (W j) (pieces j) :=
    hwitness n Θ₁ Θ₂ φ (D j) (hD j) R L B hR hL₀ hB₀ hsys₀ hj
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
    · simpa only [U, hj, ite_true] using (hw j hj).fixedExceptional hsys2 (by positivity)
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
