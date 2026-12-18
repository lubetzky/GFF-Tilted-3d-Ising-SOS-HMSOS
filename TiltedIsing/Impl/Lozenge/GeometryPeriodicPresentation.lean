-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicConnectivity
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicOrientations

/-!
# The deterministic witness has a source periodic presentation

The proof of Proposition 3.10 [`prop:periodic-witness`] uses the very same six quotient classes both for
geometry and for the periodic entropy count. This module constructs
that presentation from the original cover; no class closure, size,
exceptional budget or connectedness conclusion is assumed.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set

noncomputable section

local instance geometryPeriodicPresentationQuotientDecidableEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _
local instance geometryPeriodicPresentationTileDecidableEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
attribute [local instance] Classical.propDecidable

/-- Every tile of the enlargement belongs to the given periodic tiling. -/
theorem periodicStackEnlargement_subset_tiling {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (φ : Set (HexVertex × HexVertex))
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece) (L R : ℝ)
    (hT : (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ) :
    periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ := by
  intro q hq
  rcases hq with hq | hq
  · obtain ⟨j, e, he, rfl⟩ := Set.mem_iUnion.mp hq
    exact ⟨e, he.1, rfl⟩
  · exact hT (periodicRowRemainder_subset n Θ₁ Θ₂ T pieces L hq)

/-- Construct the actual periodic class-union presentation of the
source enlargement. The equality premise only identifies a finite
carrier with that deterministic construction, as in the planar helper.
This helper is not itself claimed as the full periodic-witness node. -/
theorem periodicStackEnlargement_presentation_of_eq (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n Θ₁ Θ₂ : ℕ+) (R L B m : ℝ),
      2 ≤ R → C * R ^ 2 ≤ L → C * L ≤ B → 1 ≤ m →
      2 < flatTorusSystole n Θ₁ Θ₂ →
      ∀ (ι : Type*) [Fintype ι] (φ : Set (HexVertex × HexVertex)),
      IsPerfectHoneycombMatching φ →
      ∀ (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂)),
      (∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2) →
      ∀ (T W : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece),
      (T : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ →
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ T : Set _)).Connected →
      T = Finset.univ.biUnion (fun i => projectedPieceTiles n Θ₁ Θ₂ (pieces i)) →
      (Fintype.card ι : ℝ) ≤ C₀ * m →
      (∀ q ∈ T,
        ((Finset.univ.filter fun i => q ∈ projectedPieceTiles n Θ₁ Θ₂ (pieces i)).card : ℝ) ≤ C₀) →
      (∀ i J, pieces i = .inr J → (J.tiles : Set _) ⊆ φ) →
      (∀ i ∈ retainedRows pieces L, ∀ J, pieces i = .inr J →
        Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)) →
      B * m ≤ T.card →
      (W : Set _) = periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R →
      ∀ root ∈ periodicPatternSupport n Θ₁ Θ₂ W,
      ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ R (C * L / B) (C * R ^ 2 / L) W.card root,
        p.tiles = periodicTilePattern n Θ₁ Θ₂ W ∧ p.tiling = φ ∧
        p.remainder = periodicTilePattern n Θ₁ Θ₂ (periodicRowRemainder n Θ₁ Θ₂ T pieces L) ∧
        (∀ i, p.classes i = periodicTilePattern n Θ₁ Θ₂
          (projectedTubeClassTiles n Θ₁ Θ₂ φ (retainedRow pieces L) (sixTubeClassPair i) R)) := by
  classical
  obtain ⟨Cc, hCc, hb⟩ := periodicStackEnlargement_countBounds C₀ hC₀
  let C := Cc + 1
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hCcC : Cc ≤ C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro n Θ₁ Θ₂ R L B m hR hL hB hm hsys ι _ φ hφ M hM T W pieces hT hconn
    hcover hpieces hmult hrows hinj hmass hW root hroot
  have hCp : 0 < C := by linarith
  have hLpos : 0 < L := lt_of_lt_of_le (mul_pos hCp (sq_pos_of_pos (by linarith))) hL
  have hBpos : 0 < B := lt_of_lt_of_le (mul_pos hCp hLpos) hB
  have hL' : Cc * R ^ 2 ≤ L := (mul_le_mul_of_nonneg_right hCcC (sq_nonneg R)).trans hL
  have hB' : Cc * L ≤ B := (mul_le_mul_of_nonneg_right hCcC hLpos.le).trans hB
  obtain ⟨_, hexc, hrem⟩ := hb n Θ₁ Θ₂ R L B m hR hL' hB' hm ι φ hφ T pieces
    hcover hpieces hmult hrows hinj hmass
  let U := fun i : Fin 6 => projectedTubeClassTiles n Θ₁ Θ₂ φ
    (retainedRow pieces L) (sixTubeClassPair i) R
  let E := periodicRowRemainder n Θ₁ Θ₂ T pieces L
  have hUnion : W = (Finset.univ.biUnion U) ∪ E := by
    apply Finset.coe_injective
    rw [hW, periodicStackEnlargement_class_decomposition]
    simp only [Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, U, E]
  have hTW : T ⊆ W := by
    intro q hq
    rw [← Finset.mem_coe, hW]
    exact subset_periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L hR hrows hq
  have hTcard : (T.card : ℝ) ≤ W.card := by exact_mod_cast Finset.card_le_card hTW
  have hWφ : (W : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ := by
    rw [hW]
    exact periodicStackEnlargement_subset_tiling n Θ₁ Θ₂ φ T pieces L R hT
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
  have hX : X ≤ C * R ^ 2 / L * W.card := by
    have hh : ENNReal.ofReal X ≤ ENNReal.ofReal (Cc * R ^ 2 / L * T.card) := by
      rw [hXcast]
      exact hexc
    have hr := (ENNReal.ofReal_le_ofReal_iff (by positivity :
      0 ≤ Cc * R ^ 2 / L * T.card)).mp hh
    exact hr.trans (by gcongr)
  have hXactual : (∑ i : Fin 6,
      ((periodicOrientedTiles (sixTubeClassPair i).2 (periodicTilePattern n Θ₁ Θ₂ (U i))).card : ℝ)) ≤
        C * R ^ 2 / L * W.card := by
    apply le_trans _ hX
    apply Finset.sum_le_sum
    intro i hi
    exact_mod_cast periodicOrientedTiles_tilePattern_card_le n Θ₁ Θ₂ hsys (sixTubeClassPair i).2 (U i)
  refine ⟨{
    tiles := periodicTilePattern n Θ₁ Θ₂ W
    classes := fun i => periodicTilePattern n Θ₁ Θ₂ (U i)
    remainder := periodicTilePattern n Θ₁ Θ₂ E
    orientations := fun i => (sixTubeClassPair i).2
    matching := periodicTilePattern_matching n Θ₁ Θ₂ φ hφ M hM W hWφ
    size_eq := periodicTilePattern_card n Θ₁ Θ₂ φ hφ M hM W hWφ
    union_eq := by
      rw [hUnion, periodicTilePattern_union, periodicTilePattern_biUnion]
      ext e
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    tiling := φ
    perfect := hφ
    periodic := M
    agreement := hM
    centers := fun i => projectedTubeClassCenters n Θ₁ Θ₂ (retainedRow pieces L) (sixTubeClassPair i)
    subset_tiling := by
      intro e he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a, ha, rfl⟩ := hWφ hq
      exact ⟨a, ha, (periodicTileEdge_project n Θ₁ Θ₂ a (hφ.1 a ha)).symm⟩
    connected := by
      rw [periodicTilePattern_support]
      exact periodicStackEnlargement_connected_of_eq n Θ₁ Θ₂ φ hφ T W pieces
        hLpos hR hrows hcover hconn hW
    rooted := by rw [periodicTilePattern_support]; exact hroot
    closure_eq := fun i => projectedTubeClass_support n Θ₁ Θ₂ φ hφ M hM
      (retainedRow pieces L) (sixTubeClassPair i) R
    remainder_le := by
      have hc : ((periodicTilePattern n Θ₁ Θ₂ E).card : ℝ) ≤ E.card := by
        exact_mod_cast Finset.card_image_le (s := E) (f := periodicTileEdge n Θ₁ Θ₂)
      exact hc.trans (hrem.trans (by gcongr))
    exceptional_le := hXactual
    }, rfl, rfl, rfl, fun _ => rfl⟩

end

end TiltedIsing.Impl.Lozenge
