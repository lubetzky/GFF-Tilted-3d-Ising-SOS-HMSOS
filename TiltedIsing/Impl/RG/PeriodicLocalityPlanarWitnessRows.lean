-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityCoverRows

/-! # Reading the actual planar witness through its complete walls

§3.1.2 [`sec:fattening`]; the proof of Lemma 4.10 [`lem:periodic-locality`]. The original footprint is retained;
only active rows passing the length cutoff add a tube. This is the
planar counterpart of the actual periodic witness membership formula.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- Exact membership in the existing planar footprint witness, including
all original dots, short rows, and complete long-wall tubes. -/
theorem mem_footprintStackWitness_iff_wallTube
    (φ : Cube → Bool) (hm : Monotone3 φ) (he : ∀ i, HasFiberEnds i φ)
    (S : Finset Square) (L R : ℝ) (hR : 2 ≤ R) (e : HexVertex × HexVertex) :
    e ∈ footprintStackWitness φ hm he S L R hR ↔
      e ∈ footprintStackPattern φ S ∨
      ∃ x ∈ footprintStackNeighborhood S, ∃ d : Fin 2,
        footprintStackNeighbor x d ∈ footprintStackNeighborhood S ∧
        L ≤ ((footprintStackRow φ (x,d)).length : ℝ) ∧
        e ∈ straightTube (surfacePlaquetteImage φ) (footprintStackRow φ (x,d)) R := by
  classical
  rw [← Finset.mem_coe,footprintStackWitness_coe]
  constructor
  · rintro (ht | ht)
    · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ht
      have hp := retainedRow_piece (footprintStackPieces φ S) L j
      have hl := retainedRow_length (footprintStackPieces φ S) L j
      rcases hi : j.val with x | a
      · simp [hi,footprintStackPieces] at hp
      · have hrow : retainedRow (footprintStackPieces φ S) L j = footprintStackRow φ a.val := by
          simpa only [hi,footprintStackPieces,Sum.inr.injEq] using hp.symm
        have ha := Finset.mem_filter.mp a.property
        have hx := (Finset.mem_product.mp ha.1).1
        exact Or.inr ⟨a.val.1,hx,a.val.2,ha.2,hrow ▸ hl,hrow ▸ hj⟩
    · exact Or.inl (Finset.sdiff_subset ht)
  · rintro (ht | ⟨x,hx,d,ha,hl,ht⟩)
    · exact subset_stackEnlargement (surfacePlaquetteImage φ) (footprintStackPattern φ S)
        (footprintStackPieces φ S) L hR (footprintStackPattern_in_tiling φ hm he S)
        (footprintStackPieces_cover φ S) ht
    · have ha' : (x,d) ∈ footprintStackEdges S := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,ha⟩
      let i : ↥(footprintStackNeighborhood S) ⊕ ↥(footprintStackEdges S) := .inr ⟨(x,d),ha'⟩
      have hi : footprintStackPieces φ S i = .inr (footprintStackRow φ (x,d)) := rfl
      let j : ↥(retainedRows (footprintStackPieces φ S) L) :=
        ⟨i,(mem_retainedRows_iff_exists _ _ _).mpr ⟨_,hi,hl⟩⟩
      have hj : retainedRow (footprintStackPieces φ S) L j = footprintStackRow φ (x,d) :=
        Sum.inr.inj ((retainedRow_piece _ _ j).symm.trans hi)
      exact Or.inl (Set.mem_iUnion.mpr ⟨j,hj.symm ▸ ht⟩)

end
end TiltedIsing.Impl.RG

