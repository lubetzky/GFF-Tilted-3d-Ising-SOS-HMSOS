-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.ReconstructionMatching

/-!
# Shared edges are visible at corners

The geometric bridge between positive coordinate bonds and corner incidences in
the proof of Theorem 2.7 [`thm:reconstruction`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The four bonds bounding an elementary coordinate square. -/
def reconstructionSquareBond (c : Cube) (i j : Fin 3) : Fin 4 → Bond :=
  ![(c, i), (c, j), (c + TiltedIsing.unitVec j, i), (c + TiltedIsing.unitVec i, j)]

/-- All four faces through an elementary square share a visible grid corner. -/
theorem reconstructionSquare_corner (c : Cube) (i j : Fin 3) (hij : i < j) :
    ∃ (v : Square) (a : Fin 4 → DecoratedLetter) (z : Fin 4 → ℤ),
      (∀ k, cornerFaceBond v (a k) (z k) = reconstructionSquareBond c i j k) ∧
      ∀ k l, k ≠ l → CornerFaceAdjacent v (a k) (decoratedRank (a k) (z k))
        (a l) (decoratedRank (a l) (z l)) := by
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · refine ⟨(c.1 + 1, c.2.1 + 1),
      ![.arrow 3 false, .arrow 2 false, .arrow 0 false, .arrow 1 false],
      fun _ => c.2.2, ?_, ?_⟩
    · intro k; fin_cases k <;>
        simp [cornerFaceBond, cornerLetterLocation, reconstructionSquareBond,
          TiltedIsing.unitVec, Prod.add_def]
    · intro k l hkl; fin_cases k <;> fin_cases l <;>
        simp_all [CornerFaceAdjacent, decoratedRank]
  · refine ⟨(c.1 + 1, c.2.1),
      ![.arrow 0 false, .dot 1, .arrow 0 false, .dot 0],
      ![c.2.2, c.2.2, c.2.2 + 1, c.2.2], ?_, ?_⟩
    · intro k; fin_cases k <;>
        simp [cornerFaceBond, cornerLetterLocation, decoratedCornerSquare,
          cornerSquare, reconstructionSquareBond, TiltedIsing.unitVec, Prod.add_def]
    · intro k l hkl; fin_cases k <;> fin_cases l <;>
        norm_num [CornerFaceAdjacent, decoratedRank, decoratedCornerSquare,
          decoratedCornerEdge, cornerSquare, cornerEdge, SqAdj] at * <;> omega
  · refine ⟨(c.1, c.2.1 + 1),
      ![.arrow 1 false, .dot 2, .arrow 1 false, .dot 0],
      ![c.2.2, c.2.2, c.2.2 + 1, c.2.2], ?_, ?_⟩
    · intro k; fin_cases k <;>
        simp [cornerFaceBond, cornerLetterLocation, decoratedCornerSquare,
          cornerSquare, reconstructionSquareBond, TiltedIsing.unitVec, Prod.add_def]
    · intro k l hkl; fin_cases k <;> fin_cases l <;>
        norm_num [CornerFaceAdjacent, decoratedRank, decoratedCornerSquare,
          decoratedCornerEdge, cornerSquare, cornerEdge, SqAdj] at * <;> omega

/-- A member of the elementary square's four bonds has an index. -/
theorem reconstructionSquare_index (c : Cube) (i j : Fin 3) (b : Bond)
    (hb : b = (c, i) ∨ b = (c, j) ∨ b = (c + TiltedIsing.unitVec j, i) ∨
      b = (c + TiltedIsing.unitVec i, j)) :
    ∃ k, reconstructionSquareBond c i j k = b := by
  rcases hb with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

/-- Every shared lattice edge is seen at one corner line (the proof of Theorem 2.7 [`thm:reconstruction`]). -/
theorem plaquetteAdj_cornerFaceBond (b b' : Bond) (hadj : TiltedIsing.PlaquetteAdj b b') :
    ∃ v a a' z z', cornerFaceBond v a z = b ∧ cornerFaceBond v a' z' = b' ∧
      CornerFaceAdjacent v a (decoratedRank a z) a' (decoratedRank a' z') := by
  obtain ⟨hne, c, i, j, hij, hb, hb'⟩ := hadj
  have hs : ∃ (i j : Fin 3), i < j ∧
      (∃ k, reconstructionSquareBond c i j k = b) ∧
      (∃ l, reconstructionSquareBond c i j l = b') := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, reconstructionSquare_index c i j b hb,
        reconstructionSquare_index c i j b' hb'⟩
    · refine ⟨j, i, hgt, reconstructionSquare_index c j i b ?_,
        reconstructionSquare_index c j i b' ?_⟩
      · tauto
      · tauto
  obtain ⟨i, j, hij, ⟨k, hk⟩, ⟨l, hl⟩⟩ := hs
  obtain ⟨v, a, z, he, ha⟩ := reconstructionSquare_corner c i j hij
  exact ⟨v, a k, a l, z k, z l, (he k).trans hk, (he l).trans hl,
    ha k l (by intro h; subst l; exact hne (hk.symm.trans hl))⟩

/-- Reading arrow directions preserves doubled heights. -/
theorem actualCornerLetter_rank (σ : Cube → Bool) (v : Square)
    (a : DecoratedLetter) (z t : ℤ) :
    decoratedRank (actualCornerLetter σ v a z) t = decoratedRank a t := by
  cases a <;> rfl

/-- Incidence does not depend on the direction bit read from the actual spins. -/
theorem actualCornerLetter_adjacent (σ : Cube → Bool) (v : Square)
    (a b : DecoratedLetter) (z t r s : ℤ) :
    CornerFaceAdjacent v (actualCornerLetter σ v a z) r
      (actualCornerLetter σ v b t) s ↔ CornerFaceAdjacent v a r b s := by
  cases a <;> cases b <;> rfl

/-- Adjacent actual faces have valid incident occurrences at a common corner. -/
theorem plaquetteAdj_cornerOccurrences (σ : Cube → Bool) (b b' : Bond)
    (hb : b ∈ disagreementBonds σ) (hb' : b' ∈ disagreementBonds σ)
    (hadj : TiltedIsing.PlaquetteAdj b b') :
    ∃ v a a', ∃ (z : decoratedLetterLevels σ v a)
      (z' : decoratedLetterLevels σ v a'),
      cornerFaceBond v a z = b ∧ cornerFaceBond v a' z' = b' ∧
      CornerFaceAdjacent v a (decoratedRank a z) a' (decoratedRank a' z') := by
  obtain ⟨v, a, a', z, z', he, he', ha⟩ := plaquetteAdj_cornerFaceBond b b' hadj
  refine ⟨v, actualCornerLetter σ v a z, actualCornerLetter σ v a' z',
    ⟨z, actualCornerLetter_mem σ v a z (he ▸ hb)⟩,
    ⟨z', actualCornerLetter_mem σ v a' z' (he' ▸ hb')⟩, ?_, ?_, ?_⟩
  · exact (actualCornerLetter_bond σ v a z z).trans he
  · exact (actualCornerLetter_bond σ v a' z' z').trans he'
  · simpa only [actualCornerLetter_rank, actualCornerLetter_adjacent] using ha

end TiltedIsing.Impl.Tetris
