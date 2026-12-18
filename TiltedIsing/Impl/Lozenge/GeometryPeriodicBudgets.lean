-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicClasses

/-!
# Periodic witness size and exceptional-tile budgets

The proof of Proposition 3.10 [`prop:periodic-witness`] obtains the source budgets from injectivity of retained
rows and multiplicity of the quotient cover. Tube injectivity is never
assumed: both union size and exceptional size only decrease on projection.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set

noncomputable section

local instance geometryPeriodicBudgetsTileDecidableEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

attribute [local instance] Classical.propDecidable

/-- The double-counting bound for the actual quotient cover. -/
theorem projectedPieceMass_bound {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece) (C₀ : ℝ)
    (hcover : T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)))
    (hmult : ∀ q ∈ T,
      ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ C₀) :
    (∑ i, ((projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ)) ≤ C₀ * T.card := by
  classical
  let P := fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)
  have hsubset : ∀ i, P i ⊆ T := by
    intro i q hq
    rw [hcover]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hq⟩
  have hdouble : (∑ i, (P i).card) =
      ∑ q ∈ T, (Finset.univ.filter fun i => q ∈ P i).card := by
    calc
      _ = ∑ i, ∑ q ∈ T, if q ∈ P i then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have hf : T.filter (fun q => q ∈ P i) = P i := by
          ext q
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨hsubset i h, h⟩⟩
        rw [← Finset.sum_filter, hf]
        simp
      _ = ∑ q ∈ T, ∑ i, if q ∈ P i then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [← Finset.sum_filter]
        simp
  calc
    _ = ∑ q ∈ T, ((Finset.univ.filter fun i => q ∈ P i).card : ℝ) := by
      exact_mod_cast hdouble
    _ ≤ ∑ _q ∈ T, C₀ := Finset.sum_le_sum hmult
    _ = _ := by simp [mul_comm]

/-- Injective retained row lifts have the same source total-length
budget as planar rows (the proof of Proposition 3.10 [`prop:periodic-witness`]). -/
theorem projectedRetainedRow_length_sum {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece) (C₀ L : ℝ)
    (hcover : T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)))
    (hmult : ∀ q ∈ T,
      ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ C₀)
    (hinj : ∀ i ∈ retainedRows pieces L, ∀ J, pieces i = .inr J →
      Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)) :
    (∑ j : ↥(retainedRows pieces L), ((retainedRow pieces L j).length : ℝ)) ≤ C₀ * T.card := by
  classical
  have hmass := projectedPieceMass_bound n Θ₁ Θ₂ T pieces C₀ hcover hmult
  calc
    _ = ∑ j : ↥(retainedRows pieces L),
        ((projectedPieceTiles n Θ₁ Θ₂ (pieces j.val)).card : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [retainedRow_piece pieces L j]
      dsimp only [projectedPieceTiles]
      rw [Finset.card_image_iff.mpr (hinj j.val j.property _ (retainedRow_piece pieces L j)),
        (retainedRow pieces L j).card_tiles]
    _ = ∑ i ∈ retainedRows pieces L,
        ((projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) :=
      Finset.sum_coe_sort (retainedRows pieces L)
        (fun i => ((projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ))
    _ ≤ ∑ i, ((projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg (fun i => Nat.cast_nonneg _)
    _ ≤ _ := hmass

/-- Projecting a class and selecting an orientation is exactly the
image of that orientation's planar tiles. -/
theorem projectedTubeClass_exceptional_image {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (rows : ι → StraightRow)
    (p : Fin 3 × Fin 3) (R : ℝ) :
    {q ∈ (projectedTubeClassTiles n Θ₁ Θ₂ φ rows p R : Set (PeriodicTile n Θ₁ Θ₂)) | q.2 = p.2} =
      projectPeriodicTile n Θ₁ Θ₂ ''
        {e ∈ tubeClass φ rows Finset.univ p R | edgeOrientation e.1 e.2 = p.2} := by
  classical
  ext q
  constructor
  · rintro ⟨hq, ho⟩
    obtain ⟨e, he, rfl⟩ := (Set.Finite.mem_toFinset _).mp hq
    exact ⟨e, ⟨he, ho⟩, rfl⟩
  · rintro ⟨e, ⟨he, ho⟩, rfl⟩
    exact ⟨(Set.Finite.mem_toFinset _).mpr ⟨e, he, rfl⟩, ho⟩

/-- Exceptional counts only decrease in each class under projection. -/
theorem projectedTubeClass_exceptional_sum_le {ι : Type*} [Fintype ι] (n Θ₁ Θ₂ : ℕ+)
    (φ : Set (HexVertex × HexVertex)) (rows : ι → StraightRow) (R : ℝ) :
    (∑ p : Fin 3 × Fin 3,
      ({q ∈ (projectedTubeClassTiles n Θ₁ Θ₂ φ rows p R : Set (PeriodicTile n Θ₁ Θ₂)) | q.2 = p.2}.encard : ENNReal)) ≤
    ∑ p : Fin 3 × Fin 3,
      ({e ∈ tubeClass φ rows Finset.univ p R | edgeOrientation e.1 e.2 = p.2}.encard : ENNReal) := by
  apply Finset.sum_le_sum
  intro p hp
  rw [projectedTubeClass_exceptional_image]
  exact_mod_cast Set.encard_image_le (projectPeriodicTile n Θ₁ Θ₂) _

/-- Size, exceptional-class and remainder bounds for the deterministic
periodic enlargement. These use only the source cover budgets and
injective rows; the projected tubes may overlap or wrap. The separate
connectivity, fatness and footprint obligations are not hypotheses. -/
theorem periodicStackEnlargement_countBounds (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Θ₁ Θ₂ : ℕ+) (R L B m : ℝ),
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece),
      T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ q ∈ T,
        ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ C₀) →
      (∀ i J, pieces i = .inr J → (J.tiles : Set _) ⊆ φ) →
      (∀ i ∈ retainedRows pieces L, ∀ J, pieces i = .inr J →
        Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)) →
      B * m ≤ T.card →
      (periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R).encard ≤
        ENNReal.ofReal (C * R * T.card) ∧
      (∑ p : Fin 3 × Fin 3,
        ({q ∈ (projectedTubeClassTiles n Θ₁ Θ₂ φ (retainedRow pieces L) p R : Set (PeriodicTile n Θ₁ Θ₂)) |
          q.2 = p.2}.encard : ENNReal)) ≤
        ENNReal.ofReal (C * R ^ 2 / L * T.card) ∧
      ((periodicRowRemainder n Θ₁ Θ₂ T pieces L).card : ℝ) ≤ C * L / B * T.card := by
  classical
  obtain ⟨Ct, hCt, ht⟩ := tubeUnion_bound_of_length_sum
  obtain ⟨Ce, hCe, he⟩ := exceptionalClasses_bound_of_length_sum
  let C := (Ct + Ce + 1) * C₀ + 1
  have hC₀pos : 0 < C₀ := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; nlinarith
  have hCtC : Ct * C₀ + 1 ≤ C := by dsimp [C]; nlinarith
  have hCeC : Ce * C₀ ≤ C := by dsimp [C]; nlinarith
  have hC₀C : C₀ ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, hC, ?_⟩
  intro n Θ₁ Θ₂ R L B m hR hL hB hm ι _ φ hφ T pieces hcover hpieces hmult hrows hinj hmass
  have hL' : R ^ 2 ≤ L := by nlinarith [sq_nonneg R]
  have hL1 : 1 ≤ L := by nlinarith
  have hLpos : 0 < L := by linarith
  have hBpos : 0 < B := lt_of_lt_of_le (mul_pos hC hLpos) hB
  have hsum := projectedRetainedRow_length_sum n Θ₁ Θ₂ T pieces C₀ L hcover hmult hinj
  have hrows' : ∀ j : ↥(retainedRows pieces L),
      ((retainedRow pieces L j).tiles : Set _) ⊆ φ := by
    intro j
    exact hrows j.val _ (retainedRow_piece pieces L j)
  have htube := ht C₀ T.card L R hC₀pos.le (by positivity) hL' hR
    ↥(retainedRows pieces L) φ hφ (retainedRow pieces L) (retainedRow_length pieces L) hsum
  have hexc := he C₀ T.card L R hC₀pos.le (by positivity) hLpos hR
    ↥(retainedRows pieces L) φ hφ (retainedRow pieces L) hrows'
    (retainedRow_length pieces L) hsum
  have hrem := periodicRowRemainder_mass_bound n Θ₁ Θ₂ T pieces hL1 hBpos hC₀pos.le
    hcover hpieces hmass
  refine ⟨?_, ?_, hrem.trans ?_⟩
  · have himage :
        ((⋃ j : ↥(retainedRows pieces L),
          projectedTube n Θ₁ Θ₂ φ (retainedRow pieces L j) R).encard : ENNReal) ≤
        ((⋃ j : ↥(retainedRows pieces L),
          straightTube φ (retainedRow pieces L j) R).encard : ENNReal) := by
      simp only [projectedTube, ← Set.image_iUnion]
      exact_mod_cast Set.encard_image_le (projectPeriodicTile n Θ₁ Θ₂) _
    have hu := Set.encard_union_le
      (⋃ j : ↥(retainedRows pieces L), projectedTube n Θ₁ Θ₂ φ (retainedRow pieces L j) R)
      (periodicRowRemainder n Θ₁ Θ₂ T pieces L : Set _)
    have hu' := ENat.toENNReal_mono hu
    change ENat.toENNRealRingHom _ ≤ ENat.toENNRealRingHom _ at hu'
    simp only [map_add, ENat.toENNRealRingHom_apply, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hu'
    change ((periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R).encard : ENNReal) ≤ _ at hu'
    have hremT : ((periodicRowRemainder n Θ₁ Θ₂ T pieces L).card : ℝ) ≤ T.card := by
      exact_mod_cast Finset.card_le_card (periodicRowRemainder_subset n Θ₁ Θ₂ T pieces L)
    calc
      _ ≤ _ := hu'
      _ ≤ ENNReal.ofReal (Ct * C₀ * R * T.card) + ENNReal.ofReal (T.card : ℝ) := by
        apply add_le_add (himage.trans htube)
        exact_mod_cast Finset.card_le_card (periodicRowRemainder_subset n Θ₁ Θ₂ T pieces L)
      _ = ENNReal.ofReal (Ct * C₀ * R * T.card + T.card) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hh := mul_le_mul_of_nonneg_right hCtC (show 0 ≤ R * T.card by positivity)
        nlinarith [Nat.cast_nonneg (α := ℝ) T.card])
  · exact (projectedTubeClass_exceptional_sum_le n Θ₁ Θ₂ φ (retainedRow pieces L) R).trans
      (hexc.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  · gcongr

end

end TiltedIsing.Impl.Lozenge
