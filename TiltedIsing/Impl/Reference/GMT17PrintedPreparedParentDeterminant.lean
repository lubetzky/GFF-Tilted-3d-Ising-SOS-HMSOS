-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTreeWords
public import TiltedIsing.Impl.RG.TruncatedExpectationSigns
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOccurrence
import TiltedIsing.Impl.Reference.GMT17NativeWickDeterminant
import TiltedIsing.Impl.RG.TruncatedExpectationCumulantBridge
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic

/-! # The determinant forest formula at a prepared printed parent

The fast occurrences retain their original labels and insertion owners. The
permutation to black/white order and the external shuffle are separate signs.
The forest expansion is algebraic at a fixed selection and placement.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem exteriorWord_ofFn {M : Type*} [AddCommGroup M] [Module ℂ M]
    {n : ℕ} (v : Fin n → M) :
    exteriorWord (List.ofFn v) = ExteriorAlgebra.ιMulti ℂ n v := by
  rw [ExteriorAlgebra.ιMulti_apply, exteriorWord, List.map_ofFn]
  rfl

private theorem exteriorWord_eq_smul_of_reorder {α M : Type*} [AddCommGroup M] [Module ℂ M]
    (v : α → M) (fast grouped : List α) (σ : Equiv.Perm (Fin fast.length))
    (hσ : List.ofFn (fast.get ∘ σ) = grouped) :
    exteriorWord (fast.map v) =
      ((σ.sign : ℤ) : ℂ) • exteriorWord (grouped.map v) := by
  have h₁ : List.ofFn (v ∘ fast.get) = fast.map v := by
    rw [← List.map_ofFn, List.ofFn_get]
  have h₂ : List.ofFn ((v ∘ fast.get) ∘ σ) = grouped.map v := by
    rw [show (v ∘ fast.get) ∘ σ = v ∘ (fast.get ∘ σ) from rfl, ← List.map_ofFn, hσ]
  rw [← h₁, ← h₂, exteriorWord_ofFn, exteriorWord_ofFn]
  have he : ExteriorAlgebra.ιMulti ℂ fast.length ((v ∘ fast.get) ∘ σ) =
      ((σ.sign : ℤ) : ℂ) • ExteriorAlgebra.ιMulti ℂ fast.length (v ∘ fast.get) := by
    simpa only [Units.smul_def, Int.cast_smul_eq_zsmul] using
      (ExteriorAlgebra.ιMulti ℂ fast.length).map_perm (v ∘ fast.get) σ
  rw [he, smul_smul]
  rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]

private theorem pfaffian_eq_scalarWick {M α : Type*} [AddCommGroup M] [Module ℂ M]
    (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0) (v : α → M) (fast : List α) :
    planePfaffian (fun i j => B (v i) (v j)) fast.length fast =
      ExteriorAlgebra.algebraMapInv (exteriorWick B hB (exteriorWord (fast.map v))) := by
  rw [planePfaffian_exteriorWick_project ExteriorAlgebra.algebraMapInv B hB v _ fast
    (fun _ _ => by simp [ExteriorAlgebra.algebraMapInv]) (fun _ _ _ _ => rfl)]
  simp

private theorem matrixBilinear_isAlt_of_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ι → ι → ℂ) (hC : ∀ i j, C i j = -C j i) (v : ι → ℂ) :
    Matrix.toBilin' (Matrix.of C) v v = 0 := by
  rw [Matrix.toBilin'_apply]
  have he : (∑ i, ∑ j, v i * (Matrix.of C) i j * v j) =
      -(∑ i, ∑ j, v i * (Matrix.of C) i j * v j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.of_apply]
    rw [hC i j]
    ring
  linear_combination he / 2

/-- The signed Pfaffian of the original fast word equals the determinant
of the same black-to-white entries, with the sign of the actual reordering. -/
theorem preparedParent_pfaffian_eq_colourDet_of_reorder {ι : Type*} [Fintype ι]
    {n : ℕ} (C : ι → ι → ℂ) (hC : ∀ i j, C i j = -C j i)
    (fast : List ι) (b w : Fin n → ι) (σ : Equiv.Perm (Fin fast.length))
    (hσ : List.ofFn (fast.get ∘ σ) = List.ofFn b ++ List.ofFn w)
    (hb : ∀ i j, C (b i) (b j) = 0) :
    planePfaffian C fast.length fast =
      ((σ.sign : ℤ) : ℂ) * pairNormalization n * (Matrix.of fun i j => C (b i) (w j)).det := by
  classical
  let B := Matrix.toBilin' (Matrix.of C)
  let v (i : ι) : ι → ℂ := Pi.single i 1
  have hB : ∀ x, B x x = 0 := matrixBilinear_isAlt_of_skew C hC
  have hpair (i j : ι) : B (v i) (v j) = C i j :=
    Matrix.toBilin'_single (Matrix.of C) i j
  calc
    _ = ExteriorAlgebra.algebraMapInv (exteriorWick B hB (exteriorWord (fast.map v))) := by
      simp only [← pfaffian_eq_scalarWick, hpair]
    _ = _ := by
      rw [exteriorWord_eq_smul_of_reorder v fast _ σ hσ, map_smul, map_smul, smul_eq_mul]
      simp only [List.map_append, exteriorWord, List.prod_append]
      rw [← exteriorWord, ← exteriorWord, List.map_ofFn, List.map_ofFn,
        exteriorWord_ofFn, exteriorWord_ofFn,
        scalarWick_grouped_det B hB (v ∘ b) (v ∘ w) (fun i j => (hpair _ _).trans (hb i j))]
      simp only [Function.comp_apply, hpair, mul_assoc]

/-- An unbalanced fast word vanishes already at each partition mask. -/
theorem preparedParent_pfaffian_eq_zero_of_colourImbalance {ι : Type*} [Fintype ι]
    {r n : ℕ} (C : ι → ι → ℂ) (hC : ∀ i j, C i j = -C j i)
    (fast : List ι) (b : Fin r → ι) (w : Fin n → ι) (σ : Equiv.Perm (Fin fast.length))
    (hσ : List.ofFn (fast.get ∘ σ) = List.ofFn b ++ List.ofFn w)
    (hb : ∀ i j, C (b i) (b j) = 0) (hw : ∀ i j, C (w i) (w j) = 0) (hbal : r ≠ n) :
    planePfaffian C fast.length fast = 0 := by
  classical
  let B := Matrix.toBilin' (Matrix.of C)
  let v (i : ι) : ι → ℂ := Pi.single i 1
  have hB : ∀ x, B x x = 0 := matrixBilinear_isAlt_of_skew C hC
  have hpair (i j : ι) : B (v i) (v j) = C i j :=
    Matrix.toBilin'_single (Matrix.of C) i j
  calc
    _ = ExteriorAlgebra.algebraMapInv (exteriorWick B hB (exteriorWord (fast.map v))) := by
      simp only [← pfaffian_eq_scalarWick, hpair]
    _ = 0 := by
      rw [exteriorWord_eq_smul_of_reorder v fast _ σ hσ, map_smul, map_smul, smul_eq_mul]
      simp only [List.map_append, exteriorWord, List.prod_append]
      rw [← exteriorWord, ← exteriorWord, List.map_ofFn, List.map_ofFn,
        exteriorWord_ofFn, exteriorWord_ofFn,
        scalarWick_grouped_unbalanced B hB (v ∘ b) (v ∘ w)
          (fun i j => (hpair _ _).trans (hb i j)) (fun i j => (hpair _ _).trans (hw i j)) hbal,
        mul_zero]

/-- At a fixed parent placement and selection, the signed connected
Pfaffian of prepared fields is the signed replica determinant on the
same fast slots. Both lists carry their original child labels when the
forest interpolates the residual entries. -/
theorem preparedParent_groupedPfaffian_eq_replica_of_reorder {s n : ℕ}
    {ι : Type*} [Fintype ι] (C : Leg → Leg → ℂ) (vertex : ι → Fin (s + 1))
    (fast : List ι) (F : ι → PlaneField) (b w : Fin n → ι)
    (σ : Equiv.Perm (Fin fast.length))
    (hσ : List.ofFn (fast.get ∘ σ) = List.ofFn b ++ List.ofFn w)
    (hC : ∀ i j, planeFieldCovariance C (F i) (F j) =
      -planeFieldCovariance C (F j) (F i))
    (hb : ∀ i j, planeFieldCovariance C (F (b i)) (F (b j)) = 0) :
    planeGroupedConnectedPfaffian C vertex fast F =
      ((σ.sign : ℤ) : ℂ) * pairNormalization n *
        gaussianReplicaConnectedMoment (vertex ∘ b) (vertex ∘ w)
          (Matrix.of fun i j => planeFieldCovariance C (F (b i)) (F (w j))) := by
  classical
  let cov (a b : ι) := planeFieldCovariance C (F a) (F b)
  unfold planeGroupedConnectedPfaffian gaussianReplicaConnectedMoment
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (topOccurrence_partitionEquiv _)
  intro P
  let K := fun i j => if P (vertex i) (vertex j) then cov i j else 0
  have hskew (i j : ι) : K i j = -K j i := by
    by_cases h : P (vertex i) (vertex j)
    · simp only [K, ite_eq_left h, ite_eq_left (P.symm' h), cov, hC i j]
    · simp only [K, ite_eq_right h, ite_eq_right (fun hh => h (P.symm' hh)), neg_zero]
  have hblack (i j : Fin n) : K (b i) (b j) = 0 := by simp [K, cov, hb]
  have hpart (i j : ι) :
      (if (Finpartition.ofSetoid P).part (vertex i) = (Finpartition.ofSetoid P).part (vertex j)
        then cov i j else 0) = K i j := by
    simp only [topOccurrence_part_eq_iff P, K]
  change _ = (-1 : ℂ) ^ ((Finpartition.ofSetoid P).parts.card - 1) *
    (((Finpartition.ofSetoid P).parts.card - 1).factorial : ℂ) *
      planePfaffian (fun i j => if (Finpartition.ofSetoid P).part (vertex i) =
        (Finpartition.ofSetoid P).part (vertex j) then cov i j else 0) fast.length fast
  simp only [hpart, preparedParent_pfaffian_eq_colourDet_of_reorder K hskew fast b w σ hσ hblack,
    Complex.real_smul, topOccurrence_card_parts]
  have hmatrix :
      gaussianReplicaMatrix P (vertex ∘ b) (vertex ∘ w) (Matrix.of fun i j => cov (b i) (w j)) =
        Matrix.of (fun i j => K (b i) (w j)) := rfl
  rw [hmatrix, ← gaussianOrderedPartitionCoefficient_eq_real_mobius,
    gaussianOrderedPartitionCoefficient_eq]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
