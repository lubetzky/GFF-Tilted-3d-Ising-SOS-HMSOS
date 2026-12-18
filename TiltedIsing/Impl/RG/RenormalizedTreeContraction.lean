-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeTests
public import TiltedIsing.Impl.RG.TruncatedExpectationNode
import Mathlib.Tactic

/-!
# Field-selected Gaussian vertices of the prescribed-history expansion

Theorem 5.17 [`thm:conditional-renormalized-trees`]; GMT20 §6.3 and Appendix B, Eq. (B.4),
https://arxiv.org/abs/1904.07526. Convention: a tree is ordered; a vertex
with s children carries 1/s!. The complete child words retain their
original order. Integrated occurrences have separate black/white labels;
external occurrences are indexed in the order of the output word.
The finite contraction is the actual normalized Berezin cumulant.
Its forest representation, including the parameter integration and
fermionic signs, is a proved equality, not additional amplitude data.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Every occurrence belongs to its declared child, at an actual place
in that child's original word. This follows from the occurrence partition. -/
theorem GaussianOccurrenceFamily.exists_word_slot
    {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N) (j : Fin N) :
    ∃ k : Fin (a.words (a.owner j)).length, (a.words (a.owner j)).get k = j := by
  have hj : j ∈ (((Finset.univ.sort (· ≤ ·)).map a.words).flatten) :=
    a.partition.mem_iff.mpr (List.mem_finRange j)
  obtain ⟨l, hl, hj⟩ := List.mem_flatten.mp hj
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hl
  subst l
  have ho := a.support i j hj
  subst i
  exact List.mem_iff_get.mp hj

/-- The location of an occurrence inside its original child word. This
is an occurrence index even when physical field positions coincide. -/
@[expose] noncomputable def GaussianOccurrenceFamily.wordSlot
    {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N) (j : Fin N) :
    Fin (a.words (a.owner j)).length := (a.exists_word_slot j).choose

@[simp] theorem GaussianOccurrenceFamily.get_wordSlot
    {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N) (j : Fin N) :
    (a.words (a.owner j)).get (a.wordSlot j) = j := (a.exists_word_slot j).choose_spec

/-- Reassemble the independent position tuples of all children using the
original occurrence partition (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def renormalizedOccurrencePositions
    {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N)
    (x : (i : Fin s) → RenormalizedPositions (a.words i).length) :
    RenormalizedPositions N := fun j => x (a.owner j) (a.wordSlot j)

/-- The output occurrence r is the retained field numbered r, following
the q black and q white contracted occurrences. -/
@[expose] def renormalizedExternalPositions {q n : ℕ}
    (x : RenormalizedPositions (q + q + n)) : RenormalizedPositions n :=
  fun r => x (Fin.natAdd (q + q) r)

/-- Original flavor/color labels of all occurrences. Black is even,
white is odd, consistently with the ordered-localization API. -/
@[expose] def renormalizedOccurrenceLabels {q n : ℕ}
    (black white : Fin q → Fin 2) (α : Fin n → Fin 4) :
    Fin (q + q + n) → Fin 4 :=
  Fin.append (Fin.append (fun i => ⟨2 * (black i).val, by omega⟩)
    (fun i => ⟨2 * (white i).val + 1, by omega⟩)) α

/-- External basis vectors use distinct ordered output occurrences.
The extra n coordinates of the even-dimensional exterior carrier
are unused coordinates of an embedding, rather than extra physical fields. -/
@[expose] noncomputable def renormalizedExternalVectors (n : ℕ) : Fin n → GeneratorSpace n :=
  fun i => Pi.single (i.castLE (by omega)) 1

/-- The extracted output monomial in its original order. -/
@[expose] noncomputable def renormalizedExternalMonomial (n : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.image (fun i : Fin n => i.castLE (by omega))

/-- The actual normalized Gaussian contraction at one vertex. Black and
white slots have distinct indices, permitting coincident physical labels.
No determinant or contraction weight is supplied by the caller. -/
@[expose] noncomputable def renormalizedVertexCumulant
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  (monomialBasis n).coord (renormalizedExternalMonomial n)
    (gaussianCovarianceJointCumulant C
      (a.insertion (gaussianPhysicalSourceVectors id id (renormalizedExternalVectors n))))

/-- The finite spatial contraction really is the integrated, signed
forest/Gram formula. All complete child words must be even; their integrated
subwords need not be balanced (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedVertexCumulant_eq_forest
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant a C =
      gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n) C
        (renormalizedExternalMonomial n) := by
  unfold renormalizedVertexCumulant
  rw [a.physical_tree_expansion id id (renormalizedExternalVectors n) C heven]
  simp only [map_sum, gaussianMarkedTreeCoefficient]

/-- Ordered tensor evaluation of child kernel functionals. Evaluation of
one child leaves every other child's variables free. It thus retains the
full coupling through the shell cumulant and the external test; children
are never replaced by their norms or unrelated scalar values. -/
@[expose] noncomputable def renormalizedTensorEvaluation
    {s : ℕ} (degree : Fin s → ℕ)
    (child : (i : Fin s) → (RenormalizedTest (degree i) → ℂ))
    (F : ((i : Fin s) → RenormalizedPositions (degree i)) → ℂ) : ℂ :=
  ((List.finRange s).foldr
    (fun i rest x => child i (fun y => rest (Function.update x i y))) F)
    (fun _ _ => (0, 0))

/-- A normalized spatial block, retaining the branching factorial and
all child distributions (GMT20 Appendix B, Eq. (B.4); the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]).
The covariance depends on the actual child positions, not on majorants. -/
@[expose] noncomputable def renormalizedSpatialBlock
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (C : RenormalizedPositions (q + q + n) → Matrix (Fin q) (Fin q) ℂ)
    (child : (i : Fin s) → (RenormalizedTest (a.words i).length → ℂ))
    (F : RenormalizedTest n) : ℂ :=
  (Nat.factorial s : ℂ)⁻¹ * renormalizedTensorEvaluation
    (fun i => (a.words i).length) child
    (fun x => let y := renormalizedOccurrencePositions a x
      renormalizedVertexCumulant a (C y) * F (renormalizedExternalPositions y))

/-- Transport the spatial block to its actual forest formula. This is an
identity of the contraction formula, including every child functional and
localization test, and uses no contracted-amplitude premise. -/
theorem renormalizedSpatialBlock_eq_forest
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (C : RenormalizedPositions (q + q + n) → Matrix (Fin q) (Fin q) ℂ)
    (child : (i : Fin s) → (RenormalizedTest (a.words i).length → ℂ))
    (F : RenormalizedTest n) :
    renormalizedSpatialBlock a C child F =
      (Nat.factorial s : ℂ)⁻¹ * renormalizedTensorEvaluation
        (fun i => (a.words i).length) child
        (fun x => let y := renormalizedOccurrencePositions a x
          gaussianMarkedTreeCoefficient a id id (renormalizedExternalVectors n) (C y)
            (renormalizedExternalMonomial n) * F (renormalizedExternalPositions y)) := by
  unfold renormalizedSpatialBlock
  simp_rw [renormalizedVertexCumulant_eq_forest a heven]

end TiltedIsing.Impl.RG
