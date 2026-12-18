-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic

/-!
# Row replacement as a rank-`k` update

This module is stage B of the proof of the weighted bulk local statistics input. For a square
matrix `K` and rows `q i`, `i < k`, we replace each row `q i` by the single entry
`K (q i) (c i)` placed in column `c i`. The result is a rank-`k` update of `K`, so the matrix
determinant lemma gives its determinant as `det K` times the product of the selected entries
times a `k × k` minor of `K⁻¹`. This is the finite-volume form of the Kasteleyn pattern
formula in Kenyon, Local statistics of lattice dimers, 1997 (arXiv:math/0105054), and
Kenyon–Okounkov–Sheffield, Dimers and amoebae, 2006 (arXiv:math-ph/0311005), §4.3.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open scoped BigOperators
open Matrix

section RowReplacement

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The matrix obtained from `K` by replacing, for every `i`, the row `q i` by the row with the
single entry `K (q i) (c i)` in column `c i`. For `q` not injective the value on the repeated
rows is a junk value; every statement below assumes injectivity of `q`. -/
noncomputable def patternRowMatrix (K : Matrix ι ι R) (q c : Fin k → ι) : Matrix ι ι R :=
  letI := Classical.propDecidable
  fun r s => if h : ∃ i, q i = r then (if s = c h.choose then K r s else 0) else K r s

omit [Fintype ι] in
/-- Row `q i` of the pattern matrix is `K (q i) (c i)` times the unit row at `c i`. -/
theorem patternRowMatrix_apply_pattern (K : Matrix ι ι R) {q : Fin k → ι}
    (hq : Function.Injective q) (c : Fin k → ι) (i : Fin k) (s : ι) :
    patternRowMatrix K q c (q i) s = if s = c i then K (q i) (c i) else 0 := by
  classical
  have h : ∃ j, q j = q i := ⟨i, rfl⟩
  have hc : h.choose = i := hq h.choose_spec
  simp only [patternRowMatrix, h, dite_true, hc]
  by_cases hs : s = c i
  · simp [hs]
  · simp [hs]

omit [Fintype ι] [DecidableEq ι] in
/-- Rows outside the range of `q` are unchanged. -/
theorem patternRowMatrix_apply_of_not_mem (K : Matrix ι ι R) (q c : Fin k → ι) {r : ι}
    (hr : ∀ i, q i ≠ r) (s : ι) : patternRowMatrix K q c r s = K r s := by
  classical
  have h : ¬ ∃ i, q i = r := fun ⟨i, hi⟩ => hr i hi
  simp only [patternRowMatrix, h, dite_false]

omit [Fintype ι] in
/-- The pattern matrix is the rank-`k` update `K + U V`, with `U` the columns `e_{q i}` and `V`
the rows `K (q i) (c i) e_{c i} - K (q i) ·`. -/
theorem patternRowMatrix_eq_add_mul (K : Matrix ι ι R) {q : Fin k → ι}
    (hq : Function.Injective q) (c : Fin k → ι) :
    patternRowMatrix K q c =
      K + (Matrix.of fun r i => if r = q i then (1 : R) else 0) *
        (Matrix.of fun i s => (if s = c i then K (q i) (c i) else 0) - K (q i) s) := by
  classical
  ext r s
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  by_cases hr : ∃ i, q i = r
  · obtain ⟨i, rfl⟩ := hr
    rw [Finset.sum_eq_single i]
    · rw [patternRowMatrix_apply_pattern K hq c i s]
      simp
    · intro j _ hj
      have : q i ≠ q j := fun h => hj (hq h).symm
      simp [this]
    · simp
  · replace hr : ∀ i, q i ≠ r := fun i hi => hr ⟨i, hi⟩
    rw [patternRowMatrix_apply_of_not_mem K q c hr s]
    rw [Finset.sum_eq_zero]
    · simp
    · intro j _
      simp [(hr j).symm]

/-- The core `k × k` computation: for invertible `K`, the correction matrix `1 + V K⁻¹ U` of the
rank-`k` update is the product of the selected entries with the minor of `K⁻¹`. -/
theorem one_add_pattern_mul_inv_mul (K : Matrix ι ι R) (hK : IsUnit K.det) {q : Fin k → ι}
    (hq : Function.Injective q) (c : Fin k → ι) :
    (1 : Matrix (Fin k) (Fin k) R) +
        (Matrix.of fun i s => (if s = c i then K (q i) (c i) else 0) - K (q i) s) * K⁻¹ *
          (Matrix.of fun r i => if r = q i then (1 : R) else 0) =
      Matrix.of fun i j => K (q i) (c i) * K⁻¹ (c i) (q j) := by
  classical
  ext i j
  have hmul : (K * K⁻¹) (q i) (q j) = if i = j then 1 else 0 := by
    rw [Matrix.mul_nonsing_inv K hK, Matrix.one_apply]
    simp [hq.eq_iff]
  have hsum : ((Matrix.of fun i s => (if s = c i then K (q i) (c i) else 0) - K (q i) s) *
      K⁻¹ * (Matrix.of fun r i => if r = q i then (1 : R) else 0)) i j =
      K (q i) (c i) * K⁻¹ (c i) (q j) - (K * K⁻¹) (q i) (q j) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.mul_apply]
    have : ∀ s, (∑ t, K⁻¹ s t * (if t = q j then (1 : R) else 0)) = K⁻¹ s (q j) := by
      intro s
      simp
    simp only [this, sub_mul, Finset.sum_sub_distrib]
    simp [ite_mul]
  rw [Matrix.add_apply, hsum, hmul, Matrix.one_apply]
  simp only [Matrix.of_apply]
  split_ifs <;> ring

/-- **Rank-`k` row replacement.** For invertible `K` and an injective family of rows `q`, the
determinant of the pattern matrix is `det K` times the product of the selected entries times the
`k × k` minor `[K⁻¹ (c i) (q j)]`. -/
theorem det_patternRowMatrix_eq (K : Matrix ι ι R) (hK : IsUnit K.det) {q : Fin k → ι}
    (hq : Function.Injective q) (c : Fin k → ι) :
    (patternRowMatrix K q c).det =
      K.det * ((∏ i, K (q i) (c i)) *
        (Matrix.of fun i j => K⁻¹ (c i) (q j)).det) := by
  rw [patternRowMatrix_eq_add_mul K hq c, Matrix.det_add_mul _ _ hK,
    one_add_pattern_mul_inv_mul K hK hq c]
  congr 1
  exact Matrix.det_mul_column (fun i => K (q i) (c i))
    (Matrix.of fun i j => K⁻¹ (c i) (q j))

/-- The same formula with the minor transposed, `[K⁻¹ (c j) (q i)]`; this is the index
convention of the plane statement, where the entry is `G (u j, b i)`. -/
theorem det_patternRowMatrix_eq_transpose (K : Matrix ι ι R) (hK : IsUnit K.det)
    {q : Fin k → ι} (hq : Function.Injective q) (c : Fin k → ι) :
    (patternRowMatrix K q c).det =
      K.det * ((∏ i, K (q i) (c i)) *
        (Matrix.of fun i j => K⁻¹ (c j) (q i)).det) := by
  rw [det_patternRowMatrix_eq K hK hq c, ← Matrix.det_transpose (Matrix.of fun i j => K⁻¹ (c j) (q i))]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The pattern matrix with no replaced rows is `K`. -/
theorem patternRowMatrix_zero (K : Matrix ι ι R) (q c : Fin 0 → ι) :
    patternRowMatrix K q c = K := by
  classical
  ext r s
  exact patternRowMatrix_apply_of_not_mem K q c (fun i => i.elim0) s

/-- The product of the pattern-matrix entries along a map `σ` is the product of the entries of
`K` when `σ` sends each `q i` to `c i`, and vanishes otherwise. This is the entrywise form of
the restriction of the permutation expansion of the determinant to the pattern. -/
theorem prod_patternRowMatrix_apply (K : Matrix ι ι R) {q : Fin k → ι}
    (hq : Function.Injective q) (c : Fin k → ι) (σ : ι → ι) :
    (∏ r, patternRowMatrix K q c r (σ r)) =
      if ∀ i, σ (q i) = c i then ∏ r, K r (σ r) else 0 := by
  classical
  by_cases h : ∀ i, σ (q i) = c i
  · simp only [h, implies_true, ↓reduceIte]
    apply Finset.prod_congr rfl
    intro r _
    by_cases hr : ∃ i, q i = r
    · obtain ⟨i, rfl⟩ := hr
      rw [patternRowMatrix_apply_pattern K hq c i, h i]
      simp
    · have hr' : ∀ i, q i ≠ r := fun i hi => hr ⟨i, hi⟩
      exact patternRowMatrix_apply_of_not_mem K q c hr' _
  · simp only [h, ↓reduceIte]
    push Not at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ (q i))
    rw [patternRowMatrix_apply_pattern K hq c i]
    simp [hi]

end RowReplacement

end TiltedIsing.Impl.Dimers

end
