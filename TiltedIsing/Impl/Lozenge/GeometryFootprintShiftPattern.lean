-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFootprintShift

/-!
# Projected footprint invariance under the common lift shift

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: recovered local columns specify the whole footprint,
including every level in every wall between adjacent columns of D‡.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Pull back a reference plaquette by the diagonal lift shift. -/
def diagonalShiftBond (k : ℤ) (b : Bond) : Bond := (b.1 - (k, k, k), b.2)

theorem footprintStackBonds_eq_of_shifted_columns (φ ψ : Cube → Bool)
    (k : ℤ) (D : Finset Square)
    (heq : ∀ x ∈ footprintStackNeighborhood (diagonalShiftSupport k D),
      TiltedIsing.columnHeight ψ x = TiltedIsing.columnHeight φ (x + (k, k)) - k) :
    footprintStackBonds ψ (diagonalShiftSupport k D) =
      (footprintStackBonds φ D).image (diagonalShiftBond k) := by
  have hsub : footprintStackBonds ψ (diagonalShiftSupport k D) ⊆
      (footprintStackBonds φ D).image (diagonalShiftBond k) := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      refine Finset.mem_image.mpr ⟨footprintStackDot φ (y + (k, k)), ?_, ?_⟩
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨y + (k, k),
          (mem_footprintStackNeighborhood_shift k D y).mp hy, rfl⟩
      · ext <;> simp [diagonalShiftBond, footprintStackDot, heq y hy, Prod.add_def,
          Prod.sub_def] <;> ring
    · obtain ⟨e, he, hb⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
      have hx : e.1 ∈ footprintStackNeighborhood (diagonalShiftSupport k D) :=
        (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
      have hy := (Finset.mem_filter.mp he).2
      have hn : footprintStackNeighbor e.1 e.2 + (k, k) =
          footprintStackNeighbor (e.1 + (k, k)) e.2 := by
        unfold footprintStackNeighbor
        abel
      have hz' : z + k ∈ footprintStackLevels φ (e.1 + (k, k), e.2) := by
        simp only [footprintStackLevels, Finset.mem_Ico, heq _ hx, heq _ hy, hn] at hz ⊢
        omega
      refine Finset.mem_image.mpr ⟨footprintStackBond (e.1 + (k, k), e.2) (z + k), ?_, ?_⟩
      · apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨_, (mem_footprintStackEdges_shift k D e).mp he,
          Finset.mem_image.mpr ⟨_, hz', rfl⟩⟩
      · ext <;> simp [diagonalShiftBond, footprintStackBond, Prod.add_def, Prod.sub_def]
  apply Finset.eq_of_subset_of_card_le hsub
  exact (Finset.card_image_le).trans (footprintStackBonds_card_eq_of_shifted_columns φ ψ k D heq).ge

theorem plaquetteEdge_diagonalShiftBond (k : ℤ) (b : Bond) :
    plaquetteEdge (diagonalShiftBond k b).1 (diagonalShiftBond k b).2 =
      plaquetteEdge b.1 b.2 := by
  rcases b with ⟨c, i⟩
  fin_cases i <;> ext <;>
    simp [diagonalShiftBond, plaquetteEdge, diagProj, blackVertex, whiteVertex, Prod.sub_def]
    <;> ring

/-- The complete projected footprint, not only its cardinality, is
unchanged by the common kernel displacement (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem footprintStackPattern_eq_of_shifted_columns (φ ψ : Cube → Bool)
    (k : ℤ) (D : Finset Square)
    (heq : ∀ x ∈ footprintStackNeighborhood (diagonalShiftSupport k D),
      TiltedIsing.columnHeight ψ x = TiltedIsing.columnHeight φ (x + (k, k)) - k) :
    footprintStackPattern ψ (diagonalShiftSupport k D) = footprintStackPattern φ D := by
  unfold footprintStackPattern
  rw [footprintStackBonds_eq_of_shifted_columns φ ψ k D heq, Finset.image_image]
  apply Finset.image_congr
  intro b hb
  exact plaquetteEdge_diagonalShiftBond k b

end
end TiltedIsing.Impl.Lozenge
