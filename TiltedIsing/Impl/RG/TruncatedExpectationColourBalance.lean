-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationGaussianExternal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Colour balance of the actual Berezin Gaussian functional

For the block-factorization step in the proof of Theorem 5.10 [`thm:truncated_expectation_bound`], unbalanced integrated
submonomials must have zero expectation, rather than being excluded by a
hypothesis. We prove the change-of-generators rule for diagonal scalings of
the actual Berezin integral. Opposite black/white scalings preserve the
quadratic action and normalized Gaussian expectation.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Diagonal change of integrated Grassmann generators. -/
@[expose] noncomputable def gaussianDiagonalScale {n : ℕ}
    (a : Fin (2 * n) → ℂ) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n where
  toFun v := fun i => a i * v i
  map_add' v w := by ext i; exact mul_add _ _ _
  map_smul' c v := by ext i; simp; ring

/-- The actual Berezin measure transforms by the determinant of the
diagonal change of generators. The proof uses spanning homogeneous wedges,
not a postulated Gaussian transformation rule. -/
theorem berezin_map_diagonal {n : ℕ} (a : Fin (2 * n) → ℂ) (F : Algebra n) :
    berezin n (ExteriorAlgebra.map (gaussianDiagonalScale a) F) =
      (∏ i, a i) * berezin n F := by
  have hmap : (berezin n).comp
      (ExteriorAlgebra.map (gaussianDiagonalScale a)).toLinearMap =
      (∏ i, a i) • berezin n := by
    apply LinearMap.ext_on (ExteriorAlgebra.ιMulti_span ℂ (GeneratorSpace n))
    rintro _ ⟨⟨k, v⟩, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      ExteriorAlgebra.map_apply_ιMulti, LinearMap.smul_apply, smul_eq_mul]
    by_cases hk : k = 2 * n
    · subst k
      have hm : Matrix.of (gaussianDiagonalScale a ∘ v) = Matrix.of v * Matrix.diagonal a := by
        ext i j
        simp [gaussianDiagonalScale, Matrix.mul_diagonal, mul_comm]
      have hd : Matrix.det (gaussianDiagonalScale a ∘ v) = Matrix.det v * ∏ i, a i := by
        calc
          _ = (Matrix.of (gaussianDiagonalScale a ∘ v)).det := rfl
          _ = (Matrix.of v).det * ∏ i, a i := by rw [hm, Matrix.det_mul, Matrix.det_diagonal]
          _ = _ := rfl
      simp only [berezin, LinearMap.smul_apply, smul_eq_mul, topCoefficient_ιMulti, hd]
      ring
    · rw [berezin_ιMulti_eq_zero _ hk, berezin_ιMulti_eq_zero _ hk, mul_zero]
  exact LinearMap.congr_fun hmap F

/-- Opposite scalings on black and white generators. -/
@[expose] noncomputable def gaussianColourWeights (n : ℕ) (c : ℂ) : Fin (2 * n) → ℂ :=
  fun i => if i.val < n then c else c⁻¹

theorem gaussianColourWeights_prod (n : ℕ) (c : ℂ) (hc : c ≠ 0) :
    (∏ i, gaussianColourWeights n c i) = 1 := by
  have h (r : ℕ) (hr : r = n + n) :
      (∏ i : Fin r, if i.val < n then c else c⁻¹) = 1 := by
    subst r
    rw [Fin.prod_univ_add]
    simp only [Fin.val_castAdd, Fin.is_lt, ite_true, Fin.val_natAdd]
    have hh : ∀ i : Fin n, ¬ n + i.val < n := fun i => by omega
    simp only [hh, ite_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_pow, mul_inv_cancel₀ hc, one_pow]
  exact h (2 * n) (by omega)

theorem gaussianDiagonalScale_black {n : ℕ} (c : ℂ) (i : Fin n) :
    gaussianDiagonalScale (gaussianColourWeights n c) (blackVector i) =
      c • blackVector i := by
  ext j
  by_cases hj : j = i.castLE (by omega)
  · subst j
    simp [gaussianDiagonalScale, gaussianColourWeights, blackVector]
  · simp [gaussianDiagonalScale, blackVector, hj]

theorem gaussianDiagonalScale_white {n : ℕ} (c : ℂ) (i : Fin n) :
    gaussianDiagonalScale (gaussianColourWeights n c) (whiteVector i) =
      c⁻¹ • whiteVector i := by
  ext j
  by_cases hj : j = (⟨n + i.val, by omega⟩ : Fin (2 * n))
  · subst j
    have hn : ¬ n + i.val < n := by omega
    simp [gaussianDiagonalScale, gaussianColourWeights, whiteVector, hn]
  · simp [gaussianDiagonalScale, whiteVector, hj]

theorem gaussianColourScale_pair {n : ℕ} (c : ℂ) (hc : c ≠ 0) (i j : Fin n) :
    ExteriorAlgebra.map (gaussianDiagonalScale (gaussianColourWeights n c)) (pair i j) =
      pair i j := by
  change ExteriorAlgebra.map (gaussianDiagonalScale (gaussianColourWeights n c))
    (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector j)) = _
  rw [map_mul, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι,
    gaussianDiagonalScale_black, gaussianDiagonalScale_white, map_smul, map_smul,
    smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul]
  rfl

/-- Colour scaling preserves the actual quadratic exponential. -/
theorem gaussianColourScale_bilinearExp {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (K : Matrix (Fin n) (Fin n) ℂ) :
    ExteriorAlgebra.map (gaussianDiagonalScale (gaussianColourWeights n c))
      (bilinearExp n K) = bilinearExp n K := by
  have hb : ExteriorAlgebra.map (gaussianDiagonalScale (gaussianColourWeights n c))
      (bilinearForm n K) = bilinearForm n K := by
    simp only [bilinearForm, map_sum, map_smul, gaussianColourScale_pair c hc]
  simp only [bilinearExp, finiteExp, map_sum, map_smul, map_pow, hb]

/-- Invariance of the actual normalized Berezin expectation under opposite
black/white scalings, including arbitrary insertions. -/
theorem gaussianExpectation_colourScale {n : ℕ} (c : ℂ) (hc : c ≠ 0)
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) (F : Algebra n) :
    gaussianExpectation K hK
      (ExteriorAlgebra.map (gaussianDiagonalScale (gaussianColourWeights n c)) F) =
      gaussianExpectation K hK F := by
  unfold gaussianExpectation
  congr 1
  calc
    _ = berezin n (ExteriorAlgebra.map (gaussianDiagonalScale (gaussianColourWeights n c))
        (F * bilinearExp n K)) := by
          rw [map_mul (ExteriorAlgebra.map _), gaussianColourScale_bilinearExp c hc K]
    _ = _ := by rw [berezin_map_diagonal, gaussianColourWeights_prod n c hc, one_mul]

/-- An integrated monomial in black-then-white order. Neither colour count
is restricted; labels may repeat. Arbitrary word orders are related to this
one by the exterior-algebra permutation signs. -/
@[expose] noncomputable def gaussianColourWord {n r s : ℕ}
    (b : Fin r → Fin n) (w : Fin s → Fin n) : Algebra n :=
  ExteriorAlgebra.ιMulti ℂ r (blackVector ∘ b) *
    ExteriorAlgebra.ιMulti ℂ s (whiteVector ∘ w)

theorem gaussianColourScale_word {n r s : ℕ} (c : ℂ)
    (b : Fin r → Fin n) (w : Fin s → Fin n) :
    ExteriorAlgebra.map (gaussianDiagonalScale (gaussianColourWeights n c))
      (gaussianColourWord b w) = (c ^ r * (c⁻¹) ^ s) • gaussianColourWord b w := by
  have hb : gaussianDiagonalScale (gaussianColourWeights n c) ∘ (blackVector ∘ b) =
      fun i => c • blackVector (b i) := by
    funext i
    exact gaussianDiagonalScale_black c (b i)
  have hw : gaussianDiagonalScale (gaussianColourWeights n c) ∘ (whiteVector ∘ w) =
      fun i => c⁻¹ • whiteVector (w i) := by
    funext i
    exact gaussianDiagonalScale_white c (w i)
  rw [gaussianColourWord, map_mul, ExteriorAlgebra.map_apply_ιMulti,
    ExteriorAlgebra.map_apply_ιMulti, hb, hw,
    AlternatingMap.map_smul_univ, AlternatingMap.map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_mul_smul_comm]
  rfl

/-- The actual normalized Berezin expectation of an unbalanced integrated
monomial is zero. This proves the vanishing needed for unbalanced partition
blocks; balance is not an added hypothesis on the input vertices. -/
theorem gaussianExpectation_colourWord_eq_zero_of_unbalanced {n r s : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (b : Fin r → Fin n) (w : Fin s → Fin n) (hrs : r ≠ s) :
    gaussianExpectation K hK (gaussianColourWord b w) = 0 := by
  have hscale := gaussianExpectation_colourScale (2 : ℂ) (by norm_num) K hK
    (gaussianColourWord b w)
  rw [gaussianColourScale_word] at hscale
  have he : gaussianExpectation K hK
      (((2 : ℂ) ^ r * ((2 : ℂ)⁻¹) ^ s) • gaussianColourWord b w) =
      ((2 : ℂ) ^ r * ((2 : ℂ)⁻¹) ^ s) *
        gaussianExpectation K hK (gaussianColourWord b w) := by
    simp [gaussianExpectation, mul_div_assoc]
  rw [he] at hscale
  have hn : (2 : ℂ) ^ r * ((2 : ℂ)⁻¹) ^ s ≠ 1 := by
    intro h
    have hh : (2 : ℂ) ^ r = (2 : ℂ) ^ s := by
      have hh := congrArg (fun z : ℂ => z * (2 : ℂ) ^ s) h
      simpa [mul_assoc, ← mul_pow] using hh
    have hh' : (2 : ℕ) ^ r = (2 : ℕ) ^ s := by exact_mod_cast hh
    exact hrs ((pow_right_injective₀ (by norm_num : 0 < (2 : ℕ)) (by norm_num)) hh')
  exact (mul_eq_zero.mp (show
      ((2 : ℂ) ^ r * ((2 : ℂ)⁻¹) ^ s - 1) *
        gaussianExpectation K hK (gaussianColourWord b w) = 0 by
      linear_combination hscale)).resolve_left (sub_ne_zero.mpr hn)

/-- The pair ordering and black-then-white ordering differ by the proved
Berezin normalization sign, for arbitrary (possibly repeated) labels. -/
theorem gaussianPairWord_eq_colourWord {n r : ℕ}
    (b w : Fin r → Fin n) :
    (List.ofFn fun i => pair (b i) (w i)).prod =
      pairNormalization r • gaussianColourWord b w :=
  prod_pairs_eq_wedges n r (blackVector ∘ b) (whiteVector ∘ w)

/-- Wick's rule for arbitrary labels in black-then-white order. Repeated
physical field labels give zero by the actual exterior relations, matching
the repeated row or column in the determinant. -/
theorem gaussianExpectation_colourWord_wick {n r : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (b w : Fin r → Fin n) :
    gaussianExpectation K hK (gaussianColourWord b w) =
      pairNormalization r * (Matrix.of fun i j => K⁻¹ (w j) (b i)).det := by
  by_cases hb : Function.Injective b
  · by_cases hw : Function.Injective w
    · have h := gaussianExpectation_wick K hK (⟨b, hb⟩ : Fin r ↪ Fin n)
        (⟨w, hw⟩ : Fin r ↪ Fin n)
      change gaussianExpectation K hK (List.ofFn fun i => pair (b i) (w i)).prod = _ at h
      rw [gaussianPairWord_eq_colourWord] at h
      have he : gaussianExpectation K hK (pairNormalization r • gaussianColourWord b w) =
          pairNormalization r * gaussianExpectation K hK (gaussianColourWord b w) := by
        simp [gaussianExpectation, mul_div_assoc]
      rw [he] at h
      have hh := congrArg (fun z : ℂ => pairNormalization r * z) h
      rw [← mul_assoc, pairNormalization_mul_self, one_mul] at hh
      exact hh
    · have hz : ExteriorAlgebra.ιMulti ℂ r (whiteVector ∘ w) = 0 := by
        apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
        exact fun hinj => hw (fun i j hij => hinj (congrArg whiteVector hij))
      obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hw
      have hd : (Matrix.of fun i j => K⁻¹ (w j) (b i)).det = 0 := by
        apply Matrix.det_zero_of_column_eq hne
        intro k
        simp only [Matrix.of_apply, hij]
      simp [gaussianColourWord, hz, gaussianExpectation, hd]
  · have hz : ExteriorAlgebra.ιMulti ℂ r (blackVector ∘ b) = 0 := by
      apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
      exact fun hinj => hb (fun i j hij => hinj (congrArg blackVector hij))
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hb
    have hd : (Matrix.of fun i j => K⁻¹ (w j) (b i)).det = 0 := by
      apply Matrix.det_zero_of_row_eq hne
      funext k
      simp only [Matrix.of_apply, hij]
    simp [gaussianColourWord, hz, gaussianExpectation, hd]

/-- The Wick determinant for arbitrary field labels, including repeated
occurrences. No injectivity hypothesis is added to the source inputs. -/
theorem gaussianExpectation_pairWord_wick {n r : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (b w : Fin r → Fin n) :
    gaussianExpectation K hK (List.ofFn fun i => pair (b i) (w i)).prod =
      (Matrix.of fun i j => K⁻¹ (w j) (b i)).det := by
  rw [gaussianPairWord_eq_colourWord]
  rw [← gaussianExpectationLinearMap_apply]
  rw [map_smul, gaussianExpectationLinearMap_apply, gaussianExpectation_colourWord_wick,
    smul_eq_mul, ← mul_assoc, pairNormalization_mul_self, one_mul]

end TiltedIsing.Impl.RG
