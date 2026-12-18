-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFatExterior
public import TiltedIsing.Impl.RG.FirstTreesPatchGaussianBridge
public import TiltedIsing.Impl.RG.FirstTreesPatchCumulant
import Mathlib.Tactic

/-! # The per-input determinant identity with external generators

§5.3 [`sec:first-integration`]. The determinant multiplies the complete fast-plus-slow
vectors. Applying it just to the fast coordinates would miss source terms.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Grassmann

/-- Exterior products of the matrix-transformed black forms gain exactly
`det K`. The vector family may contain repetitions; no independence or
non-overlap hypothesis is required for this identity. -/
theorem firstTreeExterior_matrix_identity {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (K : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → M) :
    ExteriorAlgebra.ιMulti ℂ n (fun i => ∑ j, K j i • b j) =
      K.det • ExteriorAlgebra.ιMulti ℂ n b := by
  let f : (Fin n → ℂ) →ₗ[ℂ] M := (Pi.basisFun ℂ (Fin n)).constr ℂ b
  let F := (ExteriorAlgebra.ιMulti ℂ n).compLinearMap f
  have h := congrArg (fun G : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ExteriorAlgebra ℂ M => G (fun i j => K j i))
    (fatExterior_alternating_eq_det_smul F)
  have hf (i : Fin n) : f (fun j => K j i) = ∑ j, K j i • b j := by
    simp [f, Module.Basis.constr_apply, Finsupp.linearCombination_apply, Matrix.transpose_apply]
  have hb : f ∘ (Pi.basisFun ℂ (Fin n)) = b := by
    funext i
    exact Module.Basis.constr_basis _ _ _ i
  change ExteriorAlgebra.ιMulti ℂ n (fun i => f (fun j => K j i)) =
    (Pi.basisFun ℂ (Fin n)).det (fun i j => K j i) •
      ExteriorAlgebra.ιMulti ℂ n (f ∘ (Pi.basisFun ℂ (Fin n))) at h
  have hd : (Pi.basisFun ℂ (Fin n)).det (fun i j => K j i) = K.det := by
    have hm : (Pi.basisFun ℂ (Fin n)).toMatrix (fun i j => K j i) = K := by
      ext i j
      change (Pi.basisFun ℂ (Fin n)).repr (fun k => K k j) i = K i j
      simp
    rw [Module.Basis.det_apply, hm]
  rw [hd, hb] at h
  simp_rw [hf] at h
  exact h


variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Local form of the global occurrence column matrix acting on an
arbitrary vector family. Entries outside the original input block vanish.
-/
theorem firstTreePatchColumnMatrix_sum {n t : V → ℕ} {M : Type*}
    [AddCommGroup M] [Module ℂ M]
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (f : Fin (Fintype.card (Σ i : V, Fin (n i))) → M)
    (v : V) (i : Fin (n v)) :
    (∑ k, firstTreePatchColumnMatrix S D ((firstTreePatchEnum n).symm ⟨v,i⟩) k • f k) =
      ∑ j, selectedPatchMatrix (S v) D.weights j i • f ((firstTreePatchEnum n).symm ⟨v,j⟩) := by
  calc
    _ = ∑ z : Σ v : V, Fin (n v),
        (if h : z.1 = v then selectedPatchMatrix (S v) D.weights (h ▸ z.2) i else 0) •
          f ((firstTreePatchEnum n).symm z) := by
      apply Fintype.sum_equiv (firstTreePatchEnum n)
      intro k
      dsimp only [firstTreePatchColumnMatrix]
      rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
    _ = _ := by
      rw [Fintype.sum_sigma,Finset.sum_eq_single v]
      · simp
      · intro w hw hne
        simp [hne]
      · simp

/-- The same column matrix must act on the external part of each black
field. The white row external fields are unchanged. -/
noncomputable def firstTreePatchTransformExternal {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (e : FirstTreePatchLabel n → GeneratorSpace d) (x : FirstTreePatchLabel n) :
    GeneratorSpace d :=
  if x.2 then e x else
    ∑ j, selectedPatchMatrix (S x.1.1) D.weights j x.1.2 • e (⟨x.1.1,j⟩,false)

/-- The pulled-back complete vector is the actual column combination
of fast-plus-external fields. This precedes exterior multiplication. -/
theorem firstTreePatchFullVector_column {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (e : FirstTreePatchLabel n → GeneratorSpace d) (v : V) (i : Fin (n v)) :
    firstTreeColumnExternalMap id (firstTreePatchColumnMatrix S D)
      (firstTreePatchFullVector (firstTreePatchTransformExternal S D e) (⟨v,i⟩,false)) =
      ∑ j, selectedPatchMatrix (S v) D.weights j i •
        firstTreePatchFullVector e (⟨v,j⟩,false) := by
  apply Prod.ext
  · change firstTreeColumnGeneratorMap id (firstTreePatchColumnMatrix S D)
      (whiteVector ((firstTreePatchEnum n).symm ⟨v,i⟩)) = _
    simp only [Prod.fst_sum,Prod.smul_fst,firstTreePatchFullVector,
      Bool.false_eq_true,ite_false]
    change firstTreeColumnGeneratorMap id (fun j k => firstTreePatchColumnMatrix S D j k)
      (whiteVector ((firstTreePatchEnum n).symm ⟨v,i⟩)) =
        ∑ j, selectedPatchMatrix (S v) D.weights j i • whiteVector ((firstTreePatchEnum n).symm ⟨v,j⟩)
    exact (firstTreeColumnGeneratorMap_white id (fun j k => firstTreePatchColumnMatrix S D j k)
      ((firstTreePatchEnum n).symm ⟨v,i⟩)).trans
        (firstTreePatchColumnMatrix_sum S D (fun k => whiteVector k) v i)
  · simp [firstTreeColumnExternalMap,firstTreePatchFullVector,firstTreePatchTransformExternal,
      Prod.snd_sum]

/-- The white full vector is unchanged by the block column map. -/
theorem firstTreePatchFullVector_row {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (e : FirstTreePatchLabel n → GeneratorSpace d) (v : V) (i : Fin (n v)) :
    firstTreeColumnExternalMap id (firstTreePatchColumnMatrix S D)
      (firstTreePatchFullVector (firstTreePatchTransformExternal S D e) (⟨v,i⟩,true)) =
      firstTreePatchFullVector e (⟨v,i⟩,true) := by
  apply Prod.ext
  · change firstTreeColumnGeneratorMap id (firstTreePatchColumnMatrix S D)
      (blackVector ((firstTreePatchEnum n).symm ⟨v,i⟩)) = _
    change firstTreeColumnGeneratorMap id (fun j k => firstTreePatchColumnMatrix S D j k)
      (blackVector ((firstTreePatchEnum n).symm ⟨v,i⟩)) = blackVector ((firstTreePatchEnum n).symm ⟨v,i⟩)
    exact firstTreeColumnGeneratorMap_black id (fun j k => firstTreePatchColumnMatrix S D j k)
      ((firstTreePatchEnum n).symm ⟨v,i⟩)
  · rfl

/-- Each complete transformed input is the original complete input
times its actual selected determinant, including external coordinates. -/
theorem firstTreePatchFullInput_column {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (e : FirstTreePatchLabel n → GeneratorSpace d) (v : V) :
    ExteriorAlgebra.map (firstTreeColumnExternalMap id (firstTreePatchColumnMatrix S D))
      (firstTreePatchFullInput (firstTreePatchTransformExternal S D e) v) =
      (selectedPatchMatrix (S v) D.weights).det • firstTreePatchFullInput e v := by
  simp only [firstTreePatchFullInput,map_mul,ExteriorAlgebra.map_apply_ιMulti,
    Function.comp_def]
  simp_rw [firstTreePatchFullVector_row,firstTreePatchFullVector_column]
  rw [firstTreeExterior_matrix_identity,mul_smul_comm]

/-- Exact equality of actual Gaussian connected coefficients before and
after the per-input column transformation. Nonsingularity is needed only
for division by the determinant. -/
theorem firstTreePatchSourceCumulant_eq {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (coefficient : V → ℂ) (e : FirstTreePatchLabel n → GeneratorSpace d)
    (hdet : ∀ v, coefficient v ≠ 0 → (selectedPatchMatrix (S v) D.weights).det ≠ 0) :
    gaussianCovarianceJointCumulant (firstTreePatchOriginalCovariance S D)
      (fun v => coefficient v • firstTreePatchFullInput e v) =
      firstTreePatchCumulant S D coefficient (firstTreePatchTransformExternal S D e) := by
  rw [firstTreePatchCumulant,← firstTreePatchGaussianBridge]
  congr 1
  funext v
  rw [map_smul,firstTreePatchFullInput_column,smul_smul]
  by_cases hv : coefficient v = 0
  · simp [hv]
  · rw [div_mul_cancel₀ _ (hdet v hv)]

end TiltedIsing.Impl.RG
