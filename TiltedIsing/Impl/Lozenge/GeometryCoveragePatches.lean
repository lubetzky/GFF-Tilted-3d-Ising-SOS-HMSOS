-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFatCoverage
public import TiltedIsing.Impl.Lozenge.GeometryNormalize
public import TiltedIsing.Impl.Dimers.EntropyPatch
import Mathlib.Tactic

/-! # Interior vertices of boundary-deleted entropy patches

See the proof of Lemma 5.4 [`lem:fat-coverage`]: every patch obtained by deleting the sampled crossing
edges loses only a fixed-width boundary layer, including vertices with
a lattice neighbor outside the patch. This estimate is independent of
the entropy selection of the sample.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Dimers
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Honeycomb neighbors differ by at most one in either t-coordinate. -/
theorem coverage_neighbor_bounds {v w : HexVertex} (h : honeycomb.Adj v w) :
    v.1.1 - 1 ≤ w.1.1 ∧ w.1.1 ≤ v.1.1 + 1 ∧
    v.1.2 - 1 ≤ w.1.2 ∧ w.1.2 ≤ v.1.2 + 1 := by
  rcases v with ⟨p,c⟩
  cases c with
  | false =>
    obtain ⟨i,rfl⟩ := (honeycomb_adj_white_iff p w).mp h
    fin_cases i <;> simp [honeycombWhiteNeighborCoord,blackVertex] <;> omega
  | true =>
    obtain ⟨i,rfl⟩ := (honeycomb_adj_black_iff p w).mp h
    fin_cases i <;> simp [honeycombNeighborCoord,whiteVertex] <;> omega

/-- Interior means membership together with all lattice neighbors, exactly
as specified in Lemma 5.4 [`lem:fat-coverage`]. -/
def coveragePatchInterior (L : ℕ) (T : PlaneHoneycombMatching) : Finset HexVertex :=
  (entropyInterior L T).filter fun v => ∀ w, honeycomb.Adj v w → w ∈ entropyInterior L T

/-- Vertices at distance at least two coordinate layers from the square's
boundary, the proof of Lemma 5.4 [`lem:fat-coverage`]. -/
def coverageDeep (L : ℕ) : Finset HexVertex :=
  ((Finset.Ico 2 ((L : ℤ)-2)).product (Finset.Ico 2 ((L : ℤ)-2))).product Finset.univ

/-- The deep square lies in every sampled patch interior. -/
theorem coverageDeep_subset (L : ℕ) (T : PlaneHoneycombMatching) :
    coverageDeep L ⊆ coveragePatchInterior L T := by
  intro v hv
  have hv' : 2 ≤ v.1.1 ∧ v.1.1 < (L:ℤ)-2 ∧ 2 ≤ v.1.2 ∧ v.1.2 < (L:ℤ)-2 := by
    simpa only [coverageDeep,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Ico,Finset.mem_univ,and_true,and_assoc] using hv
  have hmem (w : HexVertex) (hw :
      1 ≤ w.1.1 ∧ w.1.1 < (L:ℤ)-1 ∧ 1 ≤ w.1.2 ∧ w.1.2 < (L:ℤ)-1) :
      w ∈ entropyInterior L T := by
    have hn := coverage_neighbor_bounds (T.adjacent w)
    apply (mem_entropyInterior L T w).mpr
    constructor <;> simp only [entropySquare,entropyCells,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Ico,
      Finset.mem_univ,and_true] <;> omega
  apply Finset.mem_filter.mpr
  constructor
  · exact hmem v (by omega)
  · intro w hw
    have hn := coverage_neighbor_bounds hw
    exact hmem w (by omega)

/-- The patch interior omits at most 16L vertices of the square,
including every patch boundary vertex (the proof of Lemma 5.4 [`lem:fat-coverage`]). -/
theorem coveragePatchInterior_loss (L : ℕ) (T : PlaneHoneycombMatching) :
    ((entropySquare L) \ coveragePatchInterior L T).card ≤ 16*L := by
  have hdeep : coverageDeep L ⊆ entropySquare L := by
    intro v hv
    have hv' : 2 ≤ v.1.1 ∧ v.1.1 < (L:ℤ)-2 ∧ 2 ≤ v.1.2 ∧ v.1.2 < (L:ℤ)-2 := by
      simpa only [coverageDeep,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Ico,Finset.mem_univ,and_true,and_assoc] using hv
    simp only [entropySquare,entropyCells,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Ico,Finset.mem_univ,and_true]
    omega
  have hsq : (entropySquare L).card = 2*L^2 := by
    simp [entropySquare,entropyCells,Finset.card_product,Int.card_Ico,pow_two]
    ring
  have hdc : (coverageDeep L).card = 2*(L-4)^2 := by
    have hi : ((L:ℤ)-2-2).toNat = L-4 := by omega
    simp only [coverageDeep,Finset.product_eq_sprod,Finset.card_product,Int.card_Ico,hi,Finset.card_univ,Fintype.card_bool]
    ring
  calc
    _ ≤ ((entropySquare L) \ coverageDeep L).card :=
      Finset.card_le_card (Finset.sdiff_subset_sdiff_right _ (coverageDeep_subset L T))
    _ = 2*L^2 - 2*(L-4)^2 := by rw [Finset.card_sdiff_of_subset hdeep,hsq,hdc]
    _ ≤ _ := by
      by_cases h : 4 ≤ L
      · have he : L-4+4 = L := by omega
        have hl : L-4 ≤ L := Nat.sub_le _ _
        apply Nat.sub_le_iff_le_add.mpr
        nlinarith
      · interval_cases L <;> norm_num

/-- Coordinate translations preserve honeycomb edges. -/
theorem coverage_translate_adj (L : ℕ+) (p : HexCoord) {v w : HexVertex}
    (h : honeycomb.Adj v w) :
    honeycomb.Adj (gridTriangleTranslate L p v) (gridTriangleTranslate L p w) := by
  rcases v with ⟨q,c⟩
  cases c with
  | false =>
    obtain ⟨i,rfl⟩ := (honeycomb_adj_white_iff q w).mp h
    apply (honeycomb_adj_white_iff _ _).mpr
    refine ⟨i,?_⟩
    fin_cases i <;> ext <;>
      simp [gridTriangleTranslate,honeycombWhiteNeighborCoord,blackVertex,whiteVertex] <;> omega
  | true =>
    obtain ⟨i,rfl⟩ := (honeycomb_adj_black_iff q w).mp h
    apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨i,?_⟩
    fin_cases i <;> ext <;>
      simp [gridTriangleTranslate,honeycombNeighborCoord,blackVertex,whiteVertex] <;> omega

/-- Placing the selected patch in a grid cell (Lemma 5.4 [`lem:fat-coverage`]; the proof of Lemma 5.4 [`lem:fat-coverage`]). -/
def coveragePlacedPatch (L : ℕ+) (T : PlaneHoneycombMatching) (p : HexCoord) : Finset HexVertex :=
  (entropyInterior L T).image (gridTriangleTranslate L p)

/-- The actual interior of that placed patch. -/
def coveragePlacedInterior (L : ℕ+) (T : PlaneHoneycombMatching) (p : HexCoord) : Finset HexVertex :=
  (coveragePatchInterior L T).image (gridTriangleTranslate L p)

/-- Every counted placed-interior vertex has all its lattice neighbors
inside the placed patch. -/
theorem coveragePlacedInterior_neighbors (L : ℕ+) (T : PlaneHoneycombMatching)
    (p : HexCoord) {v : HexVertex} (hv : v ∈ coveragePlacedInterior L T p) :
    v ∈ coveragePlacedPatch L T p ∧
      ∀ w, honeycomb.Adj v w → w ∈ coveragePlacedPatch L T p := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hu,hneighbors⟩ := Finset.mem_filter.mp hu
  refine ⟨Finset.mem_image.mpr ⟨u,hu,rfl⟩,?_⟩
  intro w hw
  obtain ⟨a,rfl⟩ := (gridTriangleTranslate_bijective L p).2 w
  have ha := coverage_translate_adj L (-p) hw
  simp only [gridTriangleTranslate_add,neg_add_cancel,gridTriangleTranslate_zero] at ha
  exact Finset.mem_image.mpr ⟨a,hneighbors a ha,rfl⟩

/-- Square and interior translates have the same missing-vertex count. -/
theorem coveragePlacedInterior_loss (L : ℕ+) (T : PlaneHoneycombMatching) (p : HexCoord) :
    (cellTriangles L p \ coveragePlacedInterior L T p).card ≤ 16*(L:ℕ) := by
  have hs : cellTriangles L (0:HexCoord) = entropySquare L := by
    simp [cellTriangles,entropySquare,entropyCells]
  have hi := (gridTriangleTranslate_bijective L p).1
  have hcell : cellTriangles L p =
      (entropySquare L).image (gridTriangleTranslate L p) := by
    simpa only [zero_add,hs,translateTriangleSupport] using cellTriangles_translate L p 0
  rw [hcell,coveragePlacedInterior,← Finset.image_sdiff _ _ hi,
    Finset.card_image_of_injective _ hi]
  exact coveragePatchInterior_loss L T

end
end TiltedIsing.Impl.Lozenge
