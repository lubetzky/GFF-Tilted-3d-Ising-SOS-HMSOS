-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationIndependent
import Mathlib.Tactic

/-! # Independent covariance blocks, including unbalanced insertions

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: unbalanced or odd integrated words are allowed. Their
block expectations vanish, and the joint expectation vanishes as well.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Colour-word evaluation with an explicit equality between occurrence
counts, retaining the canonical transport of the white labels. -/
theorem gaussianCovarianceFunctional_colourWord_of_card_eq {N r s : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ) (b : Fin r → Fin N) (w : Fin s → Fin N)
    (h : r = s) :
    gaussianCovarianceFunctional C (gaussianColourWord b w) =
      pairNormalization r * (C.submatrix b (w ∘ finCongr h)).det := by
  subst s
  exact gaussianCovarianceFunctional_colourWord C b w

private theorem card_left_tag (r s : ℕ) :
    Fintype.card {i : Fin (r + s) //
      Fin.append (fun _ : Fin r => false) (fun _ : Fin s => true) i = false} = r := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_add]
  simp

/-- A balanced total word with an unbalanced independent block has zero
Wick determinant. Both rectangular blocks are retained in the statement;
no individual balance premise is introduced. -/
theorem gaussianIndependent_unbalanced_det {N r s u v : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin r → Fin N) (w : Fin s → Fin N)
    (b' : Fin u → Fin N) (w' : Fin v → Fin N)
    (h₁ : ∀ i j, C (b i) (w' j) = 0)
    (h₂ : ∀ i j, C (b' i) (w j) = 0)
    (ht : r + u = s + v) (hrs : r ≠ s) :
    (C.submatrix (Fin.append b b') (Fin.append w w' ∘ finCongr ht)).det = 0 := by
  let e := finCongr ht
  let B : Fin (r + u) → Bool := Fin.append (fun _ : Fin r => false) (fun _ : Fin u => true)
  let W : Fin (s + v) → Bool := Fin.append (fun _ : Fin s => false) (fun _ : Fin v => true)
  let M := C.submatrix (Fin.append b b') (Fin.append w w' ∘ e)
  have hM : gaussianBlockMatrix B (W ∘ e) M = M := by
    ext i j
    obtain ⟨j, rfl⟩ := e.symm.surjective j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [gaussianBlockMatrix, B, W, M, h₁, h₂]
  have hcB : Fintype.card {i // B i = false} = r := card_left_tag r u
  have hcW : Fintype.card {i // (W ∘ e) i = false} = s := by
    calc
      _ = Fintype.card {i // W i = false} :=
        Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))
      _ = s := card_left_tag s v
  have hh := gaussianBlock_det_eq_zero_of_unbalanced B (W ∘ e) M false (by
    intro h
    apply hrs
    simp only [← Nat.card_eq_fintype_card] at h hcB hcW
    exact hcB.symm.trans (h.trans hcW))
  rwa [hM] at hh

/-- If the first independent word is unbalanced, its joint expectation
with the second word is zero, even when the combined word is balanced. -/
theorem gaussianCovarianceFunctional_mul_unbalanced {N r s u v : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin r → Fin N) (w : Fin s → Fin N)
    (b' : Fin u → Fin N) (w' : Fin v → Fin N)
    (h₁ : ∀ i j, C (b i) (w' j) = 0)
    (h₂ : ∀ i j, C (b' i) (w j) = 0) (hrs : r ≠ s) :
    gaussianCovarianceFunctional C (gaussianColourWord b w * gaussianColourWord b' w') = 0 := by
  rw [gaussianColourWord_mul]
  have hz : gaussianCovarianceFunctional C
      (gaussianColourWord (Fin.append b b') (Fin.append w w')) = 0 := by
    by_cases ht : r + u = s + v
    · rw [gaussianCovarianceFunctional_colourWord_of_card_eq C _ _ ht,
        gaussianIndependent_unbalanced_det C b w b' w' h₁ h₂ ht hrs, mul_zero]
    · exact gaussianCovarianceFunctional_unbalanced C _ _ ht
  simpa only [Units.smul_def, map_zsmul, hz, smul_zero]

/-- Actual Gaussian factorization for independent colour words of arbitrary
lengths. In particular odd and unbalanced integrated subwords are covered. -/
theorem gaussianCovarianceFunctional_colourWords_independent {N r s u v : ℕ}
    (C : Matrix (Fin N) (Fin N) ℂ)
    (b : Fin r → Fin N) (w : Fin s → Fin N)
    (b' : Fin u → Fin N) (w' : Fin v → Fin N)
    (h₁ : ∀ i j, C (b i) (w' j) = 0)
    (h₂ : ∀ i j, C (b' i) (w j) = 0) :
    gaussianCovarianceFunctional C (gaussianColourWord b w * gaussianColourWord b' w') =
      gaussianCovarianceFunctional C (gaussianColourWord b w) *
        gaussianCovarianceFunctional C (gaussianColourWord b' w') := by
  by_cases hrs : r = s
  · subst s
    by_cases huv : u = v
    · subst v
      exact gaussianCovarianceFunctional_colourWord_independent C b w b' w' h₁ h₂
    · rw [gaussianCovarianceFunctional_unbalanced C b' w' huv, mul_zero, gaussianColourWord_mul]
      have hz := gaussianCovarianceFunctional_unbalanced C
        (Fin.append b b') (Fin.append w w') (by omega : r + u ≠ r + v)
      simpa only [Units.smul_def, map_zsmul, hz, smul_zero]
  · rw [gaussianCovarianceFunctional_unbalanced C b w hrs, zero_mul]
    exact gaussianCovarianceFunctional_mul_unbalanced C b w b' w' h₁ h₂ hrs

end TiltedIsing.Impl.RG
