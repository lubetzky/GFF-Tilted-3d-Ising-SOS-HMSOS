-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedFootprints
public import TiltedIsing.Impl.Lozenge.GeometryMarkedClosure

/-!
# Assembling simultaneous periodic classes

The proof of Proposition 3.12 [`prop:mixed-envelopes`] and the proof of Lemma 4.12 [`lem:marked-union-envelopes`] require one presentation of the union,
with the six geometric class labels kept fixed across constituents.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

/-- Taking a finite union of center sets takes the same union of open
ball cores, with no embeddedness or disjointness condition. -/
theorem flatTorusBallUnion_finite_biUnion {ι : Type*} [Fintype ι]
    (n Θ₁ Θ₂ : ℕ+) (centers : ι → Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (R : ℝ) :
    flatTorusBallUnion n Θ₁ Θ₂ (Finset.univ.biUnion centers : Set _) R =
      ⋃ j, flatTorusBallUnion n Θ₁ Θ₂ (centers j : Set _) R := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hc
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨c, hj, hxc⟩⟩
  · intro hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hj
    exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hc⟩, hxc⟩

/-- A literal six-class decomposition in one periodic tiling gives its
enumeration presentation. This helper only packages previously proved
geometric equalities and bounds; it is not a source-node replacement. -/
def periodicPresentation_of_classes {n Θ₁ Θ₂ : ℕ+} {R δ κ : ℝ}
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (M : PeriodicHoneycombMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : ∀ e ∈ φ, M.val e.1 = edgeOrientation e.1 e.2)
    (P E : Finset (PeriodicTile n Θ₁ Θ₂))
    (U : Fin 6 → Finset (PeriodicTile n Θ₁ Θ₂))
    (centers : Fin 6 → Finset (FlatDiagonalTorus n Θ₁ Θ₂)) (o : Fin 6 → Fin 3)
    (hP : P = (Finset.univ.biUnion U) ∪ E)
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' φ)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (hclosure : ∀ i, periodicPatternSupport n Θ₁ Θ₂ (U i) =
      quotientTilingClosureSupport n Θ₁ Θ₂ φ
        (flatTorusBallUnion n Θ₁ Θ₂ (centers i : Set _) R))
    (hE : (E.card : ℝ) ≤ δ * P.card)
    (hX : (∑ i, ((periodicOrientedTiles (o i) (periodicTilePattern n Θ₁ Θ₂ (U i))).card : ℝ)) ≤ κ * P.card)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hroot : root ∈ periodicPatternSupport n Θ₁ Θ₂ P) :
    PeriodicSixUnionPresentation n Θ₁ Θ₂ R δ κ P.card root :=
  { tiles := periodicTilePattern n Θ₁ Θ₂ P
    classes := fun i => periodicTilePattern n Θ₁ Θ₂ (U i)
    remainder := periodicTilePattern n Θ₁ Θ₂ E
    orientations := o
    matching := periodicTilePattern_matching n Θ₁ Θ₂ φ hφ M hM P hPφ
    size_eq := periodicTilePattern_card n Θ₁ Θ₂ φ hφ M hM P hPφ
    union_eq := by
      rw [hP, periodicTilePattern_union, periodicTilePattern_biUnion]
      ext e
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    tiling := φ
    perfect := hφ
    periodic := M
    agreement := hM
    centers := centers
    subset_tiling := by
      intro e he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨a, ha, rfl⟩ := hPφ hq
      exact ⟨a, ha, (periodicTileEdge_project n Θ₁ Θ₂ a (hφ.1 a ha)).symm⟩
    connected := by rwa [periodicTilePattern_support]
    rooted := by rwa [periodicTilePattern_support]
    closure_eq := by simpa only [periodicTilePattern_support] using hclosure
    remainder_le := (by exact_mod_cast (Finset.card_image_le (s := E)
      (f := periodicTileEdge n Θ₁ Θ₂)) :
      ((periodicTilePattern n Θ₁ Θ₂ E).card : ℝ) ≤ E.card).trans hE
    exceptional_le := hX }

/-- Convert the original retained-row exceptional count to the actual
unordered class patterns, keeping the canonical six labels. The same
labels can then be united across different footprint witnesses. -/
theorem PeriodicStackWitnessConclusion.fixedExceptional {ι : Type*} [Fintype ι]
    {n Θ₁ Θ₂ : ℕ+} {C c R L B : ℝ} {φ : Set (HexVertex × HexVertex)}
    {T W : Finset (PeriodicTile n Θ₁ Θ₂)} {pieces : ι → StackCoverPiece}
    (h : PeriodicStackWitnessConclusion n Θ₁ Θ₂ C c R L B φ T W pieces)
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
