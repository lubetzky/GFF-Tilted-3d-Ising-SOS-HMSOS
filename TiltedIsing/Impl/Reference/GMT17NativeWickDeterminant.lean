-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeWickExterior
public import TiltedIsing.Impl.Grassmann.Berezin
import all TiltedIsing.Impl.Reference.GMT17NativeWickExterior
import Mathlib.Tactic

/-! # Charged determinant realization of the exterior Wick rule

The native Wick rule allows a general skew pairing. On words arranged
in two families with vanishing within-family pairing, its scalar
contraction is the ordinary charged determinant, with the ordered sign.
This is the algebraic bridge used when doubling the Majorana labels
to use the determinant-based connected tree estimates.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.Grassmann

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

private theorem contractLeft_wedge (d : Module.Dual ℂ M) (s : ℕ) (w : Fin (s + 1) → M) :
    CliffordAlgebra.contractLeft (Q := 0) d (ExteriorAlgebra.ιMulti ℂ (s + 1) w) =
      ∑ j : Fin (s + 1), ((-1 : ℂ) ^ j.val * d (w j)) •
        ExteriorAlgebra.ιMulti ℂ s (w ∘ j.succAbove) := by
  induction s with
  | zero =>
    simp [ExteriorAlgebra.ιMulti_succ_apply, Algebra.algebraMap_eq_smul_one]
  | succ s ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    have hhead : Matrix.vecTail w = w ∘ Fin.succ := rfl
    rw [← hhead]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.val_succ, pow_succ, mul_neg_one, neg_mul, mul_smul_comm, neg_smul]
    congr 1
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    have htail : Matrix.vecTail w ∘ j.succAbove = Matrix.vecTail (w ∘ j.succ.succAbove) := by
      funext i
      simp [Matrix.vecTail, Function.comp_apply]
    rw [htail]
    simp only [Matrix.vecTail, Function.comp_apply, Fin.succ_succAbove_zero]

private theorem contractLeft_prefix (d : Module.Dual ℂ M) {r : ℕ} (b : Fin r → M)
    (hb : ∀ i, d (b i) = 0) (U : ExteriorAlgebra ℂ M) :
    CliffordAlgebra.contractLeft (Q := 0) d (ExteriorAlgebra.ιMulti ℂ r b * U) =
      (-1 : ℂ) ^ r •
        (ExteriorAlgebra.ιMulti ℂ r b * CliffordAlgebra.contractLeft (Q := 0) d U) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, CliffordAlgebra.contractLeft_ι_mul,
      hb, zero_smul, zero_sub, ih (Matrix.vecTail b) (fun i => hb i.succ)]
    rw [mul_smul_comm, pow_succ, mul_neg_one, neg_smul, mul_assoc]

private theorem exteriorWick_sameFamily (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0)
    {s : ℕ} (w : Fin s → M) (h : ∀ i j, B (w i) (w j) = 0) :
    exteriorWick B hB (ExteriorAlgebra.ιMulti ℂ s w) = ExteriorAlgebra.ιMulti ℂ s w := by
  induction s with
  | zero => simpa using exteriorWick_one B hB
  | succ s ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, exteriorWick_ι_mul,
      ih (Matrix.vecTail w) (fun i j => h i.succ j.succ)]
    have hz := contractLeft_prefix (B (w 0)) (Matrix.vecTail w) (fun i => h 0 i.succ) (1 : ExteriorAlgebra ℂ M)
    simpa [CliffordAlgebra.contractLeft_algebraMap] using
      congrArg (fun q => ExteriorAlgebra.ι ℂ (w 0) * ExteriorAlgebra.ιMulti ℂ s
        (Matrix.vecTail w) + q) hz

private theorem augmentation_wedge_succ (s : ℕ) (w : Fin (s + 1) → M) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ιMulti ℂ (s + 1) w) = 0 := by
  simp [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.algebraMapInv]

private theorem scalarWick_cons₀ (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0)
    (b : M) (U : ExteriorAlgebra ℂ M) :
    ExteriorAlgebra.algebraMapInv
      (exteriorWick B hB (ExteriorAlgebra.ι ℂ b * U)) =
      ExteriorAlgebra.algebraMapInv
        (exteriorWick B hB (CliffordAlgebra.contractLeft (Q := 0) (B b) U)) := by
  rw [exteriorWick_ι_mul, map_add, map_mul]
  have hz : ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι ℂ b) = 0 := by
    simp [ExteriorAlgebra.algebraMapInv]
  rw [hz, zero_mul, zero_add]
  congr 1
  unfold exteriorWick
  rw [CliffordAlgebra.changeForm_contractLeft]

/-- Adding a black field to a grouped word gives the Laplace expansion
over all white fields with the sign of the ordered intervening fields. -/
theorem scalarWick_grouped_succ (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0)
    {r s : ℕ} (b : Fin (r + 1) → M) (w : Fin (s + 1) → M)
    (hb : ∀ i : Fin r, B (b 0) (b i.succ) = 0) :
    ExteriorAlgebra.algebraMapInv
      (exteriorWick B hB (ExteriorAlgebra.ιMulti ℂ (r + 1) b *
        ExteriorAlgebra.ιMulti ℂ (s + 1) w)) =
      ∑ j : Fin (s + 1), ((-1 : ℂ) ^ r * (-1 : ℂ) ^ j.val * B (b 0) (w j)) *
        ExteriorAlgebra.algebraMapInv
          (exteriorWick B hB (ExteriorAlgebra.ιMulti ℂ r (Matrix.vecTail b) *
            ExteriorAlgebra.ιMulti ℂ s (w ∘ j.succAbove))) := by
  rw [ExteriorAlgebra.ιMulti_succ_apply, mul_assoc, scalarWick_cons₀,
    contractLeft_prefix (B (b 0)) (Matrix.vecTail b) hb, contractLeft_wedge, Finset.mul_sum]
  simp only [Finset.smul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, mul_assoc]

/-- The scalar exterior Wick rule is the signed determinant on a
word with equally many fields of the two charged families. -/
theorem scalarWick_grouped_det (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0)
    {r : ℕ} (b w : Fin r → M)
    (hb : ∀ i j, B (b i) (b j) = 0) :
    ExteriorAlgebra.algebraMapInv
      (exteriorWick B hB (ExteriorAlgebra.ιMulti ℂ r b * ExteriorAlgebra.ιMulti ℂ r w)) =
      pairNormalization r * (Matrix.of fun i j => B (b i) (w j)).det := by
  induction r with
  | zero => simp [exteriorWick_one, pairNormalization, Matrix.det_fin_zero]
  | succ r ih =>
    rw [scalarWick_grouped_succ B hB b w (fun i => hb 0 i.succ), pairNormalization_succ,
      Matrix.det_succ_row_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih (Matrix.vecTail b) (w ∘ j.succAbove) (fun i k => hb i.succ k.succ)]
    have hminor : (Matrix.of fun i k => B (b i.succ) (w (j.succAbove k))) =
        (Matrix.of fun i k => B (b i) (w k)).submatrix Fin.succ j.succAbove := by
      ext i k
      simp only [Matrix.of_apply, Matrix.submatrix_apply]
    simp only [Matrix.of_apply, Matrix.vecTail, Function.comp_apply]
    rw [hminor]
    ring

/-- The scalar exterior Wick rule vanishes on an unbalanced charged
word, without requiring invertibility of the covariance matrix. -/
theorem scalarWick_grouped_unbalanced (B : LinearMap.BilinForm ℂ M)
    (hB : ∀ x, B x x = 0) {r s : ℕ} (b : Fin r → M) (w : Fin s → M)
    (hb : ∀ i j, B (b i) (b j) = 0) (hw : ∀ i j, B (w i) (w j) = 0)
    (hrs : r ≠ s) :
    ExteriorAlgebra.algebraMapInv
      (exteriorWick B hB (ExteriorAlgebra.ιMulti ℂ r b * ExteriorAlgebra.ιMulti ℂ s w)) = 0 := by
  induction r generalizing s with
  | zero =>
    cases s with
    | zero => exact (hrs rfl).elim
    | succ s =>
      simp only [ExteriorAlgebra.ιMulti_zero_apply, one_mul]
      rw [exteriorWick_sameFamily B hB w hw, augmentation_wedge_succ]
  | succ r ih =>
    cases s with
    | zero =>
      simp only [ExteriorAlgebra.ιMulti_zero_apply, mul_one]
      rw [exteriorWick_sameFamily B hB b hb, augmentation_wedge_succ]
    | succ s =>
      rw [scalarWick_grouped_succ B hB b w (fun i => hb 0 i.succ)]
      apply Finset.sum_eq_zero
      intro j _
      rw [ih (Matrix.vecTail b) (w ∘ j.succAbove) (fun i k => hb i.succ k.succ)
        (fun i k => hw (j.succAbove i) (j.succAbove k)) (fun h => hrs (congrArg Nat.succ h)),
        mul_zero]

end TiltedIsing.Impl.Reference.GMT17Native
