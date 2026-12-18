-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryLatticePattern

/-!
# Footprint-size invariance under the lift ambiguity

Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: translating transverse coordinates and charges together
preserves the number of footprint dots and the lengths of complete wall
stacks. Thus the good/bad test is intrinsic to the footprint.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

theorem mem_nbhd1_latticeShift (v : Cube) (D : Finset Square) (x : Square) :
    x ∈ nbhd1 (latticeShiftSupport v D : Set Square) ↔
      x + (v.1, v.2.1) ∈ nbhd1 (D : Set Square) := by
  rw [← defectNeighborhood_coe, ← defectNeighborhood_coe]
  change x ∈ defectNeighborhood (latticeShiftSupport v D) ↔
    x + (v.1, v.2.1) ∈ defectNeighborhood D
  unfold defectNeighborhood latticeShiftSupport
  rw [Finset.image_biUnion]
  simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc, Prod.le_def,
    Prod.sub_def, Prod.add_def]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, by omega⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, by omega⟩

theorem mem_footprintStackNeighborhood_latticeShift (v : Cube) (D : Finset Square) (x : Square) :
    x ∈ footprintStackNeighborhood (latticeShiftSupport v D) ↔
      x + (v.1, v.2.1) ∈ footprintStackNeighborhood D := by
  unfold footprintStackNeighborhood latticeShiftSupport
  rw [Finset.image_biUnion]
  simp only [Finset.mem_biUnion, footprintSquareBlock, Finset.mem_Icc, Prod.le_def,
    Prod.sub_def, Prod.add_def]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, by omega⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, by omega⟩

theorem footprintStackNeighborhood_card_latticeShift (v : Cube) (D : Finset Square) :
    (footprintStackNeighborhood (latticeShiftSupport v D)).card =
      (footprintStackNeighborhood D).card := by
  apply Finset.card_bij (fun x _ => x + (v.1, v.2.1))
  · intro x hx
    exact (mem_footprintStackNeighborhood_latticeShift v D x).mp hx
  · intro x hx y hy hxy
    exact add_right_cancel hxy
  · intro x hx
    refine ⟨x - (v.1, v.2.1), ?_, by abel⟩
    apply (mem_footprintStackNeighborhood_latticeShift v D _).mpr
    simpa only [sub_add_cancel] using hx

theorem mem_footprintStackEdges_latticeShift (v : Cube) (D : Finset Square) (e : Square × Fin 2) :
    e ∈ footprintStackEdges (latticeShiftSupport v D) ↔
      (e.1 + (v.1, v.2.1), e.2) ∈ footprintStackEdges D := by
  rcases e with ⟨x, i⟩
  unfold footprintStackEdges
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.product_eq_sprod, Finset.mem_product]
  simp only [Finset.mem_univ, and_true, mem_footprintStackNeighborhood_latticeShift]
  have hn : footprintStackNeighbor x i + (v.1, v.2.1) =
      footprintStackNeighbor (x + (v.1, v.2.1)) i := by
    unfold footprintStackNeighbor
    abel
  rw [hn]

theorem latticeShiftSupport_card (v : Cube) (D : Finset Square) :
    (latticeShiftSupport v D).card = D.card :=
  Finset.card_image_of_injective _ (fun x y h => sub_left_inj.mp h)

/-- Footprint cardinality is unchanged when reference columns in D‡
are shifted together with D (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem footprintStackBonds_card_eq_of_latticeShifted_columns (φ ψ : Cube → Bool)
    (v : Cube) (D : Finset Square)
    (heq : ∀ x ∈ footprintStackNeighborhood (latticeShiftSupport v D),
      TiltedIsing.columnHeight ψ x = TiltedIsing.columnHeight φ (x + (v.1, v.2.1)) - v.2.2) :
    (footprintStackBonds ψ (latticeShiftSupport v D)).card = (footprintStackBonds φ D).card := by
  rw [footprintStackBonds_card, footprintStackBonds_card,
    footprintStackNeighborhood_card_latticeShift]
  congr 1
  apply Finset.sum_bij (fun e _ => (e.1 + (v.1, v.2.1), e.2))
  · intro e he
    exact (mem_footprintStackEdges_latticeShift v D e).mp he
  · intro e he f hf hef
    apply Prod.ext
    · exact add_right_cancel (congrArg Prod.fst hef)
    · exact (Prod.mk.inj hef).2
  · intro e he
    refine ⟨(e.1 - (v.1, v.2.1), e.2), ?_, ?_⟩
    · apply (mem_footprintStackEdges_latticeShift v D _).mpr
      simpa only [sub_add_cancel] using he
    · simp
  · intro e he
    have hx : e.1 ∈ footprintStackNeighborhood (latticeShiftSupport v D) :=
      (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have hy : footprintStackNeighbor e.1 e.2 ∈
        footprintStackNeighborhood (latticeShiftSupport v D) := (Finset.mem_filter.mp he).2
    have hn : footprintStackNeighbor e.1 e.2 + (v.1, v.2.1) =
        footprintStackNeighbor (e.1 + (v.1, v.2.1)) e.2 := by
      unfold footprintStackNeighbor
      abel
    simp only [footprintStackLevels, heq _ hx, heq _ hy, hn, Int.card_Ico]
    omega

end
end TiltedIsing.Impl.Lozenge
