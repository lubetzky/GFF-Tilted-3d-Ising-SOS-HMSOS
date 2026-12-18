-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryLatticeFootprint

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
def latticeShiftBond (v : Cube) (b : Bond) : Bond := (b.1 - v, b.2)

theorem footprintStackBonds_eq_of_latticeShifted_columns (φ ψ : Cube → Bool)
    (v : Cube) (D : Finset Square)
    (heq : ∀ x ∈ footprintStackNeighborhood (latticeShiftSupport v D),
      TiltedIsing.columnHeight ψ x = TiltedIsing.columnHeight φ (x + (v.1, v.2.1)) - v.2.2) :
    footprintStackBonds ψ (latticeShiftSupport v D) =
      (footprintStackBonds φ D).image (latticeShiftBond v) := by
  have hsub : footprintStackBonds ψ (latticeShiftSupport v D) ⊆
      (footprintStackBonds φ D).image (latticeShiftBond v) := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      refine Finset.mem_image.mpr ⟨footprintStackDot φ (y + (v.1, v.2.1)), ?_, ?_⟩
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨y + (v.1, v.2.1),
          (mem_footprintStackNeighborhood_latticeShift v D y).mp hy, rfl⟩
      · ext <;> simp [latticeShiftBond, footprintStackDot, heq y hy, Prod.add_def,
          Prod.sub_def] <;> ring
    · obtain ⟨e, he, hb⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hb
      have hx : e.1 ∈ footprintStackNeighborhood (latticeShiftSupport v D) :=
        (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
      have hy := (Finset.mem_filter.mp he).2
      have hn : footprintStackNeighbor e.1 e.2 + (v.1, v.2.1) =
          footprintStackNeighbor (e.1 + (v.1, v.2.1)) e.2 := by
        unfold footprintStackNeighbor
        abel
      have hz' : z + v.2.2 ∈ footprintStackLevels φ (e.1 + (v.1, v.2.1), e.2) := by
        simp only [footprintStackLevels, Finset.mem_Ico, heq _ hx, heq _ hy, hn] at hz ⊢
        omega
      refine Finset.mem_image.mpr ⟨footprintStackBond (e.1 + (v.1, v.2.1), e.2) (z + v.2.2), ?_, ?_⟩
      · apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨_, (mem_footprintStackEdges_latticeShift v D e).mp he,
          Finset.mem_image.mpr ⟨_, hz', rfl⟩⟩
      · ext <;> simp [latticeShiftBond, footprintStackBond, Prod.add_def, Prod.sub_def]
  apply Finset.eq_of_subset_of_card_le hsub
  exact (Finset.card_image_le).trans (footprintStackBonds_card_eq_of_latticeShifted_columns φ ψ v D heq).ge

/-- Complete projected footprints translate with the physical reference,
including all wall levels (Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]). -/
theorem footprintStackPattern_latticeShift (v : Cube) (φ : PlanarFootprintReference)
    (D : Finset Square) :
    footprintStackPattern (latticeShiftReference v φ).spin (latticeShiftSupport v D) =
      translatedPattern (-diagProj v) (footprintStackPattern φ.spin D) := by
  unfold footprintStackPattern
  rw [footprintStackBonds_eq_of_latticeShifted_columns φ.spin (latticeShiftReference v φ).spin v D
    (fun x _ => latticeShiftReference_column v φ x)]
  simp only [translatedPattern, Equiv.finsetCongr_apply, Finset.map_eq_image,
    Finset.image_image]
  apply Finset.image_congr
  intro b _
  exact translatedEdge_plaquette v b.1 b.2

end
end TiltedIsing.Impl.Lozenge
