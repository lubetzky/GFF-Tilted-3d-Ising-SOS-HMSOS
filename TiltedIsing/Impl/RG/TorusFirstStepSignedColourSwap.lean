-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepFastSiteCumulants
import Mathlib.Tactic

/-! # Signed exchange of the fast Grassmann colours

The Berezin site basis is black-first, while the selected patch
covariance has white rows and black columns. The signed exchange
preserves the transposed covariance as a functional on all words.
-/

@[expose] public section
open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG
open Grassmann Lozenge

/-- Identify the patch row generators with physical white generators
and the patch column generators with the negatives of physical black
generators. -/
noncomputable def torusFirstStepSignedColourSwap (n : ℕ) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace n :=
  (Pi.basisFun ℂ (Fin (2*n))).constr ℂ fun j =>
    if h : j.val < n then whiteVector ⟨j.val, h⟩
    else -blackVector ⟨j.val - n, by omega⟩

@[simp] theorem torusFirstStep_signedColourSwap_black {n : ℕ} (i : Fin n) :
    torusFirstStepSignedColourSwap n (blackVector i) = whiteVector i := by
  have h : blackVector i = (Pi.basisFun ℂ (Fin (2*n))) (i.castLE (by omega)) := by
    rw [Pi.basisFun_apply]
    rfl
  rw [h, torusFirstStepSignedColourSwap, Module.Basis.constr_basis]
  simp

@[simp] theorem torusFirstStep_signedColourSwap_white {n : ℕ} (i : Fin n) :
    torusFirstStepSignedColourSwap n (whiteVector i) = -blackVector i := by
  have h : whiteVector i = (Pi.basisFun ℂ (Fin (2*n))) ⟨n + i.val, by omega⟩ := by
    rw [Pi.basisFun_apply]
    rfl
  rw [h, torusFirstStepSignedColourSwap, Module.Basis.constr_basis]
  simp only [show ¬ n + i.val < n by omega, dite_false, Nat.add_sub_cancel_left]

private theorem unit_sign_smul {n : ℕ} (m : ℕ) (F : Algebra n) :
    ((-1 : ℤˣ)^m) • F = ((-1 : ℂ)^m) • F := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, mul_smul, mul_smul]
    simp [Units.neg_smul, ih]

private theorem signedColourSwap_colourWord {n r s : ℕ}
    (b : Fin r → Fin n) (w : Fin s → Fin n) :
    ExteriorAlgebra.map (torusFirstStepSignedColourSwap n) (gaussianColourWord b w) =
      ((-1 : ℂ)^(s + s*r)) • gaussianColourWord w b := by
  have hs :
      ExteriorAlgebra.ιMulti ℂ s (fun j => -blackVector (w j)) =
        ((-1 : ℂ)^s) • ExteriorAlgebra.ιMulti ℂ s (blackVector ∘ w) := by
    simpa [Function.comp_def, neg_one_smul] using
      (ExteriorAlgebra.ιMulti ℂ s).toMultilinearMap.map_smul_univ
        (fun _ => (-1 : ℂ)) (blackVector ∘ w)
  simp only [gaussianColourWord, map_mul, ExteriorAlgebra.map_apply_ιMulti,
    Function.comp_def, torusFirstStep_signedColourSwap_black, torusFirstStep_signedColourSwap_white]
  rw [hs, mul_smul_comm, ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, unit_sign_smul, smul_smul,
    ← pow_add]
  rfl

/-- The signed row-to-column exchange pulls the fast covariance back to
its transpose, including all odd and unbalanced words and singular
fast covariances. -/
theorem torusFirstStep_signedColourSwap_covariance {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) :
    (gaussianCovarianceFunctional C).comp
      (ExteriorAlgebra.map (torusFirstStepSignedColourSwap n)).toLinearMap =
        gaussianCovarianceFunctional C.transpose := by
  apply LinearMap.ext_on (gaussianColourWords_span n)
  rintro _ ⟨⟨r, s, b, w⟩, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, signedColourSwap_colourWord, map_smul]
  by_cases h : r = s
  · subst s
    rw [gaussianCovarianceFunctional_colourWord, gaussianCovarianceFunctional_colourWord]
    have he : Even (r + r*r) := by simp [Nat.even_add, Nat.even_mul]
    rw [he.neg_one_pow, one_smul]
    have ht : (C.submatrix w b).transpose = C.transpose.submatrix b w := rfl
    rw [← ht, Matrix.det_transpose]
  · rw [gaussianCovarianceFunctional_unbalanced C w b (Ne.symm h),
      gaussianCovarianceFunctional_unbalanced C.transpose b w h, smul_zero]

/-- Connected cumulants are invariant under the signed colour exchange
when the fast covariance is transposed. The external algebra is fixed. -/
theorem torusFirstStep_signedColourSwap_cumulant {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ)
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map
        ((torusFirstStepSignedColourSwap n).prodMap LinearMap.id) (X i)) =
      gaussianCovarianceJointCumulant C.transpose X :=
  torusFirstStep_fastCumulant_naturality_of_functional C C.transpose
    (torusFirstStepSignedColourSwap n) (torusFirstStep_signedColourSwap_covariance C) X

/-- In the patch colour convention, the actual shifted Fourier cumulant
pulls back to the fast site covariance with white rows and black columns. -/
theorem torusFirstStep_actualPatchRowCumulant_eq {T : RGTorusShape}
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) {d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V]
    (X : V → GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let L := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap.comp
      (torusFirstStepSignedColourSwap n)
    gaussianCovarianceJointCumulant (torusFirstTreesActualFastModeCovariance D y)
      (fun i => ExteriorAlgebra.map (L.prodMap LinearMap.id) (X i)) =
      gaussianCovarianceJointCumulant
        (Matrix.of fun i j => torusFirstStepModeGauge y *
          torusFirstStepActualFastQuotientValue D y
            ((torusFirstStepWhiteModeIndex T).symm i - (torusFirstStepBlackModeIndex T).symm j)) X := by
  intro n L
  let F := (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
  let S := torusFirstStepSignedColourSwap n
  let Id := (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    torusFirstStepModeGauge y * torusFirstStepActualFastQuotientValue D y
      ((torusFirstStepWhiteModeIndex T).symm j - (torusFirstStepBlackModeIndex T).symm i)
  have hmap (i : V) :
      ExteriorAlgebra.map (L.prodMap Id) (X i) =
        ExteriorAlgebra.map (F.prodMap Id) (ExteriorAlgebra.map (S.prodMap Id) (X i)) := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    rfl
  calc
    _ = gaussianCovarianceJointCumulant (torusFirstTreesActualFastModeCovariance D y)
          (fun i => ExteriorAlgebra.map (F.prodMap Id) (ExteriorAlgebra.map (S.prodMap Id) (X i))) :=
      congrArg _ (funext hmap)
    _ = _ := (torusFirstStep_actualFastSiteCumulant_eq D y _).trans
      (torusFirstStep_signedColourSwap_cumulant C X)

end TiltedIsing.Impl.RG
