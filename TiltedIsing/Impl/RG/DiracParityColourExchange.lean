-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityReferenceFinite
import Mathlib.Tactic

/-! # Black–white exchange for the actual Gaussian functional

The exchange in  is a substitution of exterior generators.
The identities below hold on the whole algebra, at singular covariances as
well as nonsingular ones, using the Berezin realization.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Exchange black and white generators. -/
@[expose] noncomputable def diracColourExchange (n : ℕ) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace n :=
  (Pi.basisFun ℂ (Fin (2 * n))).constr ℂ (fun j =>
    if h : j.val < n then whiteVector ⟨j.val, h⟩
    else blackVector ⟨j.val - n, by omega⟩)

@[simp] theorem diracColourExchange_black {n : ℕ} (i : Fin n) :
    diracColourExchange n (blackVector i) = whiteVector i := by
  have he : blackVector i = (Pi.basisFun ℂ (Fin (2 * n))) (i.castLE (by omega)) := by
    rw [Pi.basisFun_apply]; rfl
  rw [he, diracColourExchange, Module.Basis.constr_basis]
  simp

@[simp] theorem diracColourExchange_white {n : ℕ} (i : Fin n) :
    diracColourExchange n (whiteVector i) = blackVector i := by
  have he : whiteVector i = (Pi.basisFun ℂ (Fin (2 * n))) ⟨n + i.val, by omega⟩ := by
    rw [Pi.basisFun_apply]; rfl
  rw [he, diracColourExchange, Module.Basis.constr_basis]
  simp [show ¬n + i.val < n by omega]

/-- The sign is obtained by commuting the two actual homogeneous wedges. -/
theorem diracColourExchange_word {n r s : ℕ}
    (b : Fin r → Fin n) (w : Fin s → Fin n) :
    ExteriorAlgebra.map (diracColourExchange n) (gaussianColourWord b w) =
      ((-1 : ℤˣ) ^ (r * s)) • gaussianColourWord w b := by
  simp only [gaussianColourWord, map_mul, ExteriorAlgebra.map_apply_ιMulti]
  have hb : diracColourExchange n ∘ (blackVector ∘ b) = whiteVector ∘ b := by
    funext i; simp
  have hw : diracColourExchange n ∘ (whiteVector ∘ w) = blackVector ∘ w := by
    funext i; simp
  rw [hb, hw]
  simpa only [Nat.mul_comm] using
    ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm ℂ (whiteVector ∘ b) (blackVector ∘ w)

/-- Black–white exchange sends covariance `C` to `-Cᵀ`. This is an identity
of actual normalized Berezin functionals, including unbalanced insertions. -/
theorem gaussianCovarianceFunctional_colourExchange {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (F : Algebra n) :
    gaussianCovarianceFunctional C (ExteriorAlgebra.map (diracColourExchange n) F) =
      gaussianCovarianceFunctional (-C.transpose) F := by
  have h : (gaussianCovarianceFunctional C).comp
      (ExteriorAlgebra.map (diracColourExchange n)).toLinearMap =
      gaussianCovarianceFunctional (-C.transpose) := by
    apply LinearMap.ext_on (gaussianColourWords_span n)
    rintro _ ⟨⟨r, s, b, w⟩, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, diracColourExchange_word,
      Units.smul_def, map_zsmul]
    by_cases hrs : r = s
    · subst s
      rw [gaussianCovarianceFunctional_colourWord, gaussianCovarianceFunctional_colourWord]
      have hm : (-C.transpose).submatrix b w = -(C.submatrix w b).transpose := rfl
      rw [hm, Matrix.det_neg, Matrix.det_transpose, Fintype.card_fin]
      have hs : ((↑((-1 : ℤˣ) ^ (r * r)) : ℤ) : ℂ) = (-1 : ℂ) ^ r := by
        simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
          Int.cast_neg, Int.cast_one]
        rw [pow_mul]
        rcases Nat.even_or_odd r with hr | hr
        · simp only [hr.neg_one_pow, one_pow]
        · simp only [hr.neg_one_pow]
      simp only [zsmul_eq_mul, hs]
      ring
    · rw [gaussianCovarianceFunctional_unbalanced C w b (Ne.symm hrs),
        gaussianCovarianceFunctional_unbalanced _ b w hrs]
      simp
  exact LinearMap.congr_fun h F

/-- Odd translation kernels are skew in their two endpoints, so their
Gaussian functional is unchanged by black–white exchange. -/
theorem gaussianCovarianceFunctional_colourExchange_of_skew {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (hC : ∀ i j, C j i = -C i j) (F : Algebra n) :
    gaussianCovarianceFunctional C (ExteriorAlgebra.map (diracColourExchange n) F) =
      gaussianCovarianceFunctional C F := by
  rw [gaussianCovarianceFunctional_colourExchange]
  have he : -C.transpose = C := by
    ext i j
    change -C j i = C i j
    rw [hC, neg_neg]
  rw [he]

end TiltedIsing.Impl.RG
