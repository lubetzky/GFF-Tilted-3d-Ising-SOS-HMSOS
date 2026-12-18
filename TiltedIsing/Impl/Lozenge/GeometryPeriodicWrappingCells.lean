-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicReferenceMatching
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicCellBounds

/-!
# Cell budgets without a global connectivity assumption

For the proof of Proposition 3.10 [`prop:periodic-witness`] only the cells meeting the realized footprint path
need to be connected. The entire constructed witness has the same cell
budget even before its global connectivity is established.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Metric
noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- Endpoint support always has at most two vertices per quotient tile. -/
theorem periodicPatternSupport_card_le (n Θ₁ Θ₂ : ℕ+)
    (U : Finset (PeriodicTile n Θ₁ Θ₂)) :
    (periodicPatternSupport n Θ₁ Θ₂ U).card ≤ 2 * U.card := by
  classical
  calc
    _ ≤ ∑ q ∈ U, ({q.1, quotientNeighbor (diagonalLattice n Θ₁ Θ₂) q.1 q.2} : Finset _).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ U, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = _ := by simp [Nat.mul_comm]

/-- Endpoint support commutes with finite unions. -/
theorem periodicPatternSupport_union (n Θ₁ Θ₂ : ℕ+)
    (U V : Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicPatternSupport n Θ₁ Θ₂ (U ∪ V) =
      periodicPatternSupport n Θ₁ Θ₂ U ∪ periodicPatternSupport n Θ₁ Θ₂ V := by
  classical
  apply Finset.ext
  intro x
  simp only [periodicPatternSupport, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨q, hq, hx⟩
    exact hq.elim (fun h => Or.inl ⟨q, h, hx⟩) (fun h => Or.inr ⟨q, h, hx⟩)
  · rintro (⟨q, hq, hx⟩ | ⟨q, hq, hx⟩)
    · exact ⟨q, Or.inl hq, hx⟩
    · exact ⟨q, Or.inr hq, hx⟩

/-- Endpoint support commutes with indexed finite unions. -/
theorem periodicPatternSupport_biUnion (n Θ₁ Θ₂ : ℕ+)
    {ι : Type*} [Fintype ι] (U : ι → Finset (PeriodicTile n Θ₁ Θ₂)) :
    periodicPatternSupport n Θ₁ Θ₂ (Finset.univ.biUnion U) =
      Finset.univ.biUnion (fun i => periodicPatternSupport n Θ₁ Θ₂ (U i)) := by
  classical
  apply Finset.ext
  intro x
  simp only [periodicPatternSupport, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, ⟨i, hq⟩, hx⟩
    exact ⟨i, q, hq, hx⟩
  · rintro ⟨i, q, hq, hx⟩
    exact ⟨q, ⟨i, hq⟩, hx⟩

/-- The radius-R cell budget of the deterministic enlargement follows from
its actual six tube classes and remainder, with no connectedness premise. -/
theorem periodicStackEnlargement_radiusCells_of_eq (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Θ₁ Θ₂ : ℕ+) (R L B m : ℝ),
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      R ≤ flatTorusSystole n Θ₁ Θ₂ →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex))
        (hφ : IsPerfectHoneycombMatching φ)
        (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)),
      (∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2) →
      ∀ (T W : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece),
      T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ q ∈ T,
        ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ C₀) →
      (∀ i J, pieces i = .inr J → (J.tiles : Set _) ⊆ φ) →
      (∀ i ∈ retainedRows pieces L, ∀ J, pieces i = .inr J →
        Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)) →
      B * m ≤ T.card →
      (W : Set _) = periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R →
      ∀ N : FlatTorusNet n Θ₁ Θ₂ R,
      R ^ 2 * ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂
        (periodicPatternSupport n Θ₁ Θ₂ W))).card : ℝ) ≤
        27648 * W.card + 98 * (C * L / B) * R ^ 2 * W.card := by
  classical
  obtain ⟨C, hC, hb⟩ := periodicStackEnlargement_countBounds C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro n Θ₁ Θ₂ R L B m hR hL hB hm hsys ι _ φ hφ M hM T W pieces
    hcover hpieces hmult hrows hinj hmass hW N
  have hRpos : 0 < R := by linarith
  have hLpos : 0 < L := lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos hRpos)) hL
  have hBpos : 0 < B := lt_of_lt_of_le (mul_pos hC hLpos) hB
  obtain ⟨_, _, hrem⟩ := hb n Θ₁ Θ₂ R L B m hR hL hB hm ι φ hφ T pieces
    hcover hpieces hmult hrows hinj hmass
  let U := fun i : Fin 6 => projectedTubeClassTiles n Θ₁ Θ₂ φ
    (retainedRow pieces L) (sixTubeClassPair i) R
  let E := periodicRowRemainder n Θ₁ Θ₂ T pieces L
  let V := fun i => periodicPatternSupport n Θ₁ Θ₂ (U i)
  let V₀ := periodicPatternSupport n Θ₁ Θ₂ E
  have hUnion : W = (Finset.univ.biUnion U) ∪ E := by
    apply Finset.coe_injective
    rw [hW, periodicStackEnlargement_class_decomposition]
    simp only [Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, U, E]
  have hTW : T ⊆ W := by
    intro t ht
    rw [← Finset.mem_coe, hW]
    exact subset_periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L hR hrows ht
  have hTcard : (T.card : ℝ) ≤ W.card := by exact_mod_cast Finset.card_le_card hTW
  have hUcard (i : Fin 6) : (U i).card ≤ W.card := by
    apply Finset.card_le_card
    intro t ht
    rw [hUnion]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩)
  have hVcard (i : Fin 6) : ((V i).card : ℝ) ≤ 2 * W.card := by
    exact_mod_cast (periodicPatternSupport_card_le n Θ₁ Θ₂ (U i)).trans
      (Nat.mul_le_mul_left 2 (hUcard i))
  have hV₀ : (V₀.card : ℝ) ≤ 2 * (C * L / B) * W.card := by
    have he : (E.card : ℝ) ≤ (C * L / B) * W.card := hrem.trans (by gcongr)
    have hv : (V₀.card : ℝ) ≤ 2 * E.card := by
      exact_mod_cast periodicPatternSupport_card_le n Θ₁ Θ₂ E
    linarith
  have hsupport : periodicPatternSupport n Θ₁ Θ₂ W = (Finset.univ.biUnion V) ∪ V₀ := by
    rw [hUnion, periodicPatternSupport_union, periodicPatternSupport_biUnion]
  have hclass (i : Fin 6) : R ^ 2 *
      ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i))).card : ℝ) ≤ 2304 * (V i).card := by
    have hc := N.occupiedClosureAnchorRegion_radius_card_le hR hsys φ hφ
      (projectedTubeClassCenters n Θ₁ Θ₂ (retainedRow pieces L) (sixTubeClassPair i))
    have heq := projectedTubeClass_support n Θ₁ Θ₂ φ hφ M hM
      (retainedRow pieces L) (sixTubeClassPair i) R
    rw [periodicTilePattern_support] at heq
    dsimp only at hc
    rw [← heq] at hc
    exact hc
  have hcount : ((N.sixClassCells V V₀).card : ℝ) ≤
      (∑ i, ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i))).card : ℝ)) + 49 * V₀.card := by
    have hh := (Finset.card_union_le
      (Finset.univ.biUnion fun i => N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i)))
        (N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ V₀))).trans
      (Nat.add_le_add Finset.card_biUnion_le (N.occupiedAnchorRegion_remainder_card_le hR V₀))
    exact_mod_cast hh
  have hsum : (∑ i, R ^ 2 *
      ((N.occupiedCells (quotientAnchorRegion n Θ₁ Θ₂ (V i))).card : ℝ)) ≤ 27648 * W.card := by
    calc
      _ ≤ ∑ i : Fin 6, 2304 * ((V i).card : ℝ) := Finset.sum_le_sum fun i _ => hclass i
      _ ≤ ∑ _i : Fin 6, 2304 * (2 * (W.card : ℝ)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hVcard i) (by norm_num)
      _ = _ := by simp; ring
  have hh := mul_le_mul_of_nonneg_left hcount (sq_nonneg R)
  rw [mul_add, Finset.mul_sum, N.sixClassCells_eq_unionRegion, ← hsupport] at hh
  have hr := mul_le_mul_of_nonneg_left hV₀ (show 0 ≤ 49 * R ^ 2 by positivity)
  nlinarith

end
end TiltedIsing.Impl.Lozenge
