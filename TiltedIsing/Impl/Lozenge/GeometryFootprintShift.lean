-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryActivityShift

/-!
# Footprint-size invariance under the lift ambiguity

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]: translating transverse coordinates and charges together
preserves the number of footprint dots and the lengths of complete wall
stacks. Thus the good/bad test is intrinsic to the footprint.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

theorem mem_nbhd1_diagonalShift (k : ℤ) (D : Finset Square) (x : Square) :
    x ∈ nbhd1 (diagonalShiftSupport k D : Set Square) ↔
      x + (k, k) ∈ nbhd1 (D : Set Square) := by
  rw [← defectNeighborhood_coe, ← defectNeighborhood_coe]
  change x ∈ defectNeighborhood (diagonalShiftSupport k D) ↔
    x + (k, k) ∈ defectNeighborhood D
  unfold defectNeighborhood diagonalShiftSupport
  rw [Finset.image_biUnion]
  simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc, Prod.le_def,
    Prod.sub_def, Prod.add_def]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, by omega⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, by omega⟩

theorem mem_footprintStackNeighborhood_shift (k : ℤ) (D : Finset Square) (x : Square) :
    x ∈ footprintStackNeighborhood (diagonalShiftSupport k D) ↔
      x + (k, k) ∈ footprintStackNeighborhood D := by
  unfold footprintStackNeighborhood diagonalShiftSupport
  rw [Finset.image_biUnion]
  simp only [Finset.mem_biUnion, footprintSquareBlock, Finset.mem_Icc, Prod.le_def,
    Prod.sub_def, Prod.add_def]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, by omega⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, by omega⟩

theorem footprintStackNeighborhood_card_shift (k : ℤ) (D : Finset Square) :
    (footprintStackNeighborhood (diagonalShiftSupport k D)).card =
      (footprintStackNeighborhood D).card := by
  apply Finset.card_bij (fun x _ => x + (k, k))
  · intro x hx
    exact (mem_footprintStackNeighborhood_shift k D x).mp hx
  · intro x hx y hy hxy
    exact add_right_cancel hxy
  · intro x hx
    refine ⟨x - (k, k), ?_, by abel⟩
    apply (mem_footprintStackNeighborhood_shift k D _).mpr
    simpa only [sub_add_cancel] using hx

theorem mem_footprintStackEdges_shift (k : ℤ) (D : Finset Square) (e : Square × Fin 2) :
    e ∈ footprintStackEdges (diagonalShiftSupport k D) ↔
      (e.1 + (k, k), e.2) ∈ footprintStackEdges D := by
  rcases e with ⟨x, i⟩
  unfold footprintStackEdges
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.product_eq_sprod, Finset.mem_product]
  simp only [Finset.mem_univ, and_true, mem_footprintStackNeighborhood_shift]
  have hn : footprintStackNeighbor x i + (k, k) =
      footprintStackNeighbor (x + (k, k)) i := by
    unfold footprintStackNeighbor
    abel
  rw [hn]

theorem diagonalShiftSupport_card (k : ℤ) (D : Finset Square) :
    (diagonalShiftSupport k D).card = D.card :=
  Finset.card_image_of_injective _ (fun x y h => sub_left_inj.mp h)

/-- Footprint cardinality is unchanged when reference columns in D‡
are shifted together with D (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem footprintStackBonds_card_eq_of_shifted_columns (φ ψ : Cube → Bool)
    (k : ℤ) (D : Finset Square)
    (heq : ∀ x ∈ footprintStackNeighborhood (diagonalShiftSupport k D),
      TiltedIsing.columnHeight ψ x = TiltedIsing.columnHeight φ (x + (k, k)) - k) :
    (footprintStackBonds ψ (diagonalShiftSupport k D)).card = (footprintStackBonds φ D).card := by
  rw [footprintStackBonds_card, footprintStackBonds_card,
    footprintStackNeighborhood_card_shift]
  congr 1
  apply Finset.sum_bij (fun e _ => (e.1 + (k, k), e.2))
  · intro e he
    exact (mem_footprintStackEdges_shift k D e).mp he
  · intro e he f hf hef
    apply Prod.ext
    · exact add_right_cancel (congrArg Prod.fst hef)
    · exact (Prod.mk.inj hef).2
  · intro e he
    refine ⟨(e.1 - (k, k), e.2), ?_, ?_⟩
    · apply (mem_footprintStackEdges_shift k D _).mpr
      simpa only [sub_add_cancel] using he
    · simp
  · intro e he
    have hx : e.1 ∈ footprintStackNeighborhood (diagonalShiftSupport k D) :=
      (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    have hy : footprintStackNeighbor e.1 e.2 ∈
        footprintStackNeighborhood (diagonalShiftSupport k D) := (Finset.mem_filter.mp he).2
    have hn : footprintStackNeighbor e.1 e.2 + (k, k) =
        footprintStackNeighbor (e.1 + (k, k)) e.2 := by
      unfold footprintStackNeighbor
      abel
    simp only [footprintStackLevels, heq _ hx, heq _ hy, hn, Int.card_Ico]
    omega

end
end TiltedIsing.Impl.Lozenge
