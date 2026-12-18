-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesInputWords
public import TiltedIsing.Impl.RG.OverlappingWitnessBerezinInsertion
import Mathlib.Tactic

/-! # Occurrence-word form of the actual torus pattern insertion

Each labelled torus pattern is already a single even Grassmann word before the Fourier and
fast/slow maps. This module records its exact occurrence carrier and scalar, retaining edge
orbit labels (and hence parallel edges) as distinct ordered occurrences. It supplies the input
word side of the finite forest comparison in the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

@[expose] public section

open Classical
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lozenge.TorusPatterns

/-- One edge contributes its black endpoint followed by its white endpoint, in the source pair
order. The color tag keeps the two generators distinct even when their quotient coordinates
coincide on a short torus. -/
@[expose] noncomputable def torusFirstTreesPatternEdgeWord
    {T : RGTorusShape} (e : RGTorusEdgeOrbit T) :
    List (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :=
  [((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1, 0),
    ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1, 1)]

/-- Ordered generator word of a torus pattern, with the edge order inherited from its labelled
finite set. -/
@[expose] noncomputable def torusFirstTreesPatternWord
    {T : RGTorusShape} (P : RGTorusPattern T) :
    List (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :=
  P.1.toList.flatMap torusFirstTreesPatternEdgeWord

/-- The complete torus pattern family reindexed by `Fin`, which supplies the linear order
required by the finite occurrence-family API. -/
@[expose] noncomputable def torusFirstTreesPatternWords
    (T : RGTorusShape) :
    Fin (Fintype.card (RGTorusPattern T)) →
      List (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :=
  fun i => torusFirstTreesPatternWord ((Fintype.equivFin _).symm i)

/-- The physical black or white generator associated with one color-tagged endpoint. -/
@[expose] noncomputable def torusFirstTreesPatternWordVector
    {n : ℕ} (z : Fin n × Fin 2) : GeneratorSpace n :=
  if z.2 = 0 then blackVector z.1 else whiteVector z.1

private theorem torusFirstTrees_patternEdgeList_word_product
    {T : RGTorusShape}
    (es : List (RGTorusEdgeOrbit T)) :
    ((es.flatMap torusFirstTreesPatternEdgeWord).map fun z =>
      ExteriorAlgebra.ι ℂ (torusFirstTreesPatternWordVector z)).prod =
      (es.map fun e =>
        pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
          ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
      have hfront :
          ((torusFirstTreesPatternEdgeWord e).map
              (fun z => ExteriorAlgebra.ι ℂ (torusFirstTreesPatternWordVector z))).prod =
            pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
              ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1) := by
        simp [torusFirstTreesPatternEdgeWord, torusFirstTreesPatternWordVector,
          pair, psiB, psiW, blackVector, whiteVector]
      calc
        _ = ((torusFirstTreesPatternEdgeWord e).map
              (fun z => ExteriorAlgebra.ι ℂ (torusFirstTreesPatternWordVector z))).prod *
            ((es.flatMap torusFirstTreesPatternEdgeWord).map
              (fun z => ExteriorAlgebra.ι ℂ (torusFirstTreesPatternWordVector z))).prod := by
                simp only [List.flatMap_cons, List.map_append, List.prod_append]
        _ = _ := by rw [hfront, ih]; simp

/-- The coefficient carried by the ordered interaction word of one torus pattern. -/
@[expose] noncomputable def torusFirstTreesPatternWordScalar
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (P : RGTorusPattern T) : ℂ :=
  ((D.torusCoefficient β ξ T hT P : ℝ) : ℂ) *
    (P.1.toList.map fun e =>
      rgBerezinEdgeCoefficient T w y e * Complex.exp (A e)).prod

/-- The occurrence-family insertion of the actual edge word is the product of its original
black-white pairs in the source order. -/
theorem torusFirstTrees_patternWordFamily_insertion
    {T : RGTorusShape}
    (P : RGTorusPattern T) :
    let words := torusFirstTreesPatternWords T
    let slots := firstTreeInputWordFamily words
    slots.insertion
        (torusFirstTreesPatternWordVector ∘ firstTreeInputSlotLabel words)
        ((Fintype.equivFin (RGTorusPattern T)) P) =
      (P.1.toList.map fun e =>
        pair ((rgBerezinCoordinateIndex T).symm (rgBerezinBlackEndpoint e).1)
          ((rgBerezinCoordinateIndex T).symm (rgBerezinWhiteEndpoint e).1)).prod := by
  dsimp
  rw [firstTreeInputWordFamily_insertion]
  simp only [torusFirstTreesPatternWords, Equiv.symm_apply_apply,
    torusFirstTreesPatternWord]
  exact torusFirstTrees_patternEdgeList_word_product P.1.toList

/-- Every source-selected torus pattern gives an even complete occurrence word. -/
theorem torusFirstTrees_patternWords_even
    {T : RGTorusShape} (i : Fin (Fintype.card (RGTorusPattern T))) :
    Even (torusFirstTreesPatternWords T i).length := by
  obtain ⟨P, rfl⟩ := (Fintype.equivFin (RGTorusPattern T)).surjective i
  simp only [torusFirstTreesPatternWords, Equiv.apply_symm_apply]
  simp [torusFirstTreesPatternWord, torusFirstTreesPatternEdgeWord]

/-- The actual inserted torus interaction pattern is exactly a scalar times its complete
occurrence-family word. This is the carrier bridge needed before applying a Gaussian cumulant
forest formula to any finite family of patterns. -/
theorem torusFirstTrees_patternTerm_eq_scalar_occurrenceWord
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape}
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (P : RGTorusPattern T) :
    rgInsertedPatternTerm D β ξ hT w y A P =
      torusFirstTreesPatternWordScalar D β ξ hT w y A P •
        (firstTreeInputWordFamily (torusFirstTreesPatternWords T)).insertion
          (torusFirstTreesPatternWordVector ∘
            firstTreeInputSlotLabel (torusFirstTreesPatternWords T))
          ((Fintype.equivFin (RGTorusPattern T)) P) := by
  rw [torusFirstTrees_patternWordFamily_insertion (P := P)]
  unfold rgInsertedPatternTerm torusFirstTreesPatternWordScalar
  rw [rgBerezinEdgeTermList_factor]
  simp only [smul_smul]

/-! ## Statements

### Actual pattern occurrence word

Lean statement, verbatim: `torusFirstTrees_patternWordFamily_insertion` above.

- Pattern: `P` supplies the full orientation-labelled edge set and its inherited edge ordering.
- Occurrences: `torusFirstTreesPatternWord` lists the black and white endpoint separately for
  every edge, preserving parallel-orbit labels and the source pair order.
- Conclusion: the constructed occurrence-family insertion is exactly the original ordered
  product of edge pairs.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].

### Actual scalar pattern insertion

Lean statement, verbatim: `torusFirstTrees_patternTerm_eq_scalar_occurrenceWord` above.

- RG parameters: `D`, `β`, `ξ`, `hT`, `w`, `y`, and `A` appear in the actual source coefficient
  and edge factors.
- Scalar: `torusFirstTreesPatternWordScalar` is the interaction coefficient times the ordered
  product of the actual edge-source factors.
- Conclusion: the actual `rgInsertedPatternTerm` is exactly this scalar times the occurrence
  word, with no new assumptions.
- Source: Remark 4.5 [`rem:rg-sources`]; the proof of Theorem 5.15 [`thm:torus-first-step`].
- Limitation: this is the pre-Fourier, single-pattern word identity. It does not by itself identify the
  all-mode fast/slow convolution coefficient norm with the abstract forest contraction majorant.

### Complete-word evenness

Lean statement, verbatim: `torusFirstTrees_patternWords_even` above.

- Pattern label: `i` ranges over every pattern in the finite torus family.
- Conclusion: every constructed occurrence word has even length, the source forest formula's
  complete-vertex hypothesis.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG
