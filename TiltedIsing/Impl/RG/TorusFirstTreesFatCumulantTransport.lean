-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesFatPatchBound
public import TiltedIsing.Impl.RG.TorusFirstTreesFatPatchSelection
public import TiltedIsing.Impl.RG.TorusFirstTreesOccurrencePatchIdentification
public import TiltedIsing.Impl.RG.FirstTreesSourceExterior
import Mathlib.Tactic

/-! # Occurrence-column transport of complete torus cumulants

The finite Gaussian transport acts on the full fast/slow word. Each
input may use its selected torus matrix in occurrence order, or the
identity for thin and free-source inputs (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Classical Grassmann
open scoped BigOperators

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The block column matrix on the complete labelled fast occurrences.
One index tracks the input and the other the dimer slot within it. -/
noncomputable def torusFirstTreesInputColumnMatrix {n : V → ℕ}
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ) :
    Matrix (Fin (Fintype.card (Σ v : V, Fin (n v))))
      (Fin (Fintype.card (Σ v : V, Fin (n v)))) ℂ :=
  fun j k => if h : (firstTreePatchEnum n k).1 = (firstTreePatchEnum n j).1 then
    K (firstTreePatchEnum n j).1 (h ▸ (firstTreePatchEnum n k).2)
      (firstTreePatchEnum n j).2 else 0

/-- The black external fields change by the same columns as the fast
fields, while the white external fields retain their original values. -/
noncomputable def torusFirstTreesTransformExternal {n : V → ℕ} {d : ℕ}
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (e : FirstTreePatchLabel n → GeneratorSpace d) (x : FirstTreePatchLabel n) :
    GeneratorSpace d :=
  if x.2 then e x else
    ∑ j, K x.1.1 j x.1.2 • e (⟨x.1.1,j⟩,false)

/-- A block column acts on the slots of its own input. -/
theorem torusFirstTrees_inputColumnMatrix_sum {n : V → ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (f : Fin (Fintype.card (Σ v : V, Fin (n v))) → M)
    (v : V) (i : Fin (n v)) :
    (∑ k, torusFirstTreesInputColumnMatrix K ((firstTreePatchEnum n).symm ⟨v,i⟩) k • f k) =
      ∑ j, K v j i • f ((firstTreePatchEnum n).symm ⟨v,j⟩) := by
  calc
    _ = ∑ z : Σ v : V, Fin (n v),
        (if h : z.1 = v then K v (h ▸ z.2) i else 0) •
          f ((firstTreePatchEnum n).symm z) := by
      apply Fintype.sum_equiv (firstTreePatchEnum n)
      intro k
      dsimp only [torusFirstTreesInputColumnMatrix]
      rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single v]
      · simp
      · intro w _ hne
        simp [hne]
      · simp

private theorem inputFullVector_column {n : V → ℕ} {d : ℕ}
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (e : FirstTreePatchLabel n → GeneratorSpace d) (v : V) (i : Fin (n v)) :
    firstTreeColumnExternalMap id (torusFirstTreesInputColumnMatrix K)
      (firstTreePatchFullVector (torusFirstTreesTransformExternal K e) (⟨v,i⟩,false)) =
      ∑ j, K v j i • firstTreePatchFullVector e (⟨v,j⟩,false) := by
  apply Prod.ext
  · change firstTreeColumnGeneratorMap id (torusFirstTreesInputColumnMatrix K)
      (whiteVector ((firstTreePatchEnum n).symm ⟨v,i⟩)) = _
    simp only [Prod.fst_sum, Prod.smul_fst, firstTreePatchFullVector,
      Bool.false_eq_true, ite_false]
    exact (firstTreeColumnGeneratorMap_white id (torusFirstTreesInputColumnMatrix K)
      ((firstTreePatchEnum n).symm ⟨v,i⟩)).trans
        (torusFirstTrees_inputColumnMatrix_sum K (fun k => whiteVector k) v i)
  · simp [firstTreeColumnExternalMap, firstTreePatchFullVector,
      torusFirstTreesTransformExternal, Prod.snd_sum]

private theorem inputFullVector_row {n : V → ℕ} {d : ℕ}
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (e : FirstTreePatchLabel n → GeneratorSpace d) (v : V) (i : Fin (n v)) :
    firstTreeColumnExternalMap id (torusFirstTreesInputColumnMatrix K)
      (firstTreePatchFullVector (torusFirstTreesTransformExternal K e) (⟨v,i⟩,true)) =
      firstTreePatchFullVector e (⟨v,i⟩,true) := by
  apply Prod.ext
  · change firstTreeColumnGeneratorMap id (torusFirstTreesInputColumnMatrix K)
      (blackVector ((firstTreePatchEnum n).symm ⟨v,i⟩)) =
        blackVector ((firstTreePatchEnum n).symm ⟨v,i⟩)
    exact firstTreeColumnGeneratorMap_black id (torusFirstTreesInputColumnMatrix K)
      ((firstTreePatchEnum n).symm ⟨v,i⟩)
  · rfl

/-- The actual Gaussian cumulant with all input words untransformed equals
the cumulant with every indicated selected-column transformation. The
transformed covariance is its cross-input pullback and the scalar of each
input divides by exactly its own selected determinant. -/
theorem torusFirstTrees_connectedCumulant_selectedColumns
    {n : V → ℕ} {d : ℕ}
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (C : Matrix (Fin (Fintype.card (Σ i : V, Fin (n i))))
      (Fin (Fintype.card (Σ i : V, Fin (n i)))) ℂ)
    (coef : V → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (hdet : ∀ v, coef v ≠ 0 → (K v).det ≠ 0) :
    gaussianCovarianceJointCumulant C (fun v => coef v • firstTreePatchFullInput e v) =
      gaussianCovarianceJointCumulant
        (Matrix.of fun i j => ∑ k, torusFirstTreesInputColumnMatrix K j k * C i k)
        (fun v => (coef v / (K v).det) •
          firstTreePatchFullInput (torusFirstTreesTransformExternal K e) v) := by
  refine Eq.trans ?_ (firstTreeColumnCumulant_naturality C id
    (fun j k => torusFirstTreesInputColumnMatrix K j k)
    (fun v => (coef v / (K v).det) • firstTreePatchFullInput
      (torusFirstTreesTransformExternal K e) v))
  apply congrArg (gaussianCovarianceJointCumulant C)
  funext v
  have hfull :
      ExteriorAlgebra.map (firstTreeColumnExternalMap id (torusFirstTreesInputColumnMatrix K))
        (firstTreePatchFullInput (torusFirstTreesTransformExternal K e) v) =
        (K v).det • firstTreePatchFullInput e v := by
    simp only [firstTreePatchFullInput, map_mul, ExteriorAlgebra.map_apply_ιMulti, Function.comp_def]
    simp_rw [inputFullVector_row, inputFullVector_column]
    rw [firstTreeExterior_matrix_identity, mul_smul_comm]
  rw [map_smul, hfull, smul_smul]
  by_cases hv : coef v = 0
  · simp [hv]
  · rw [div_mul_cancel₀ _ (hdet v hv)]

end TiltedIsing.Impl.RG
