-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Trace duality for a factorization through a space of square-integrable functions -/

public section

open MeasureTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace TiltedIsing.Impl.RG

private theorem norm_sum_coordinate_mul_le {ι : Type*} [Fintype ι]
    (u v : EuclideanSpace ℂ ι) :
    ‖∑ i, u i * v i‖ ≤ ‖u‖ * ‖v‖ := by
  calc
    _ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
      simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset ι) (fun i => u i * v i)
    _ ≤ _ := by
      apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).mp
      rw [mul_pow, EuclideanSpace.norm_sq_eq u, EuclideanSpace.norm_sq_eq v]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

private theorem norm_coordinate_le {ι : Type*} [Fintype ι]
    (u : EuclideanSpace ℂ ι) (i : ι) : ‖u i‖ ≤ ‖u‖ := by
  classical
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.single_le_sum (f := fun j => ‖u j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- If the entries of a matrix are the integrals of products of the two
coordinate functions, the trace pairing is bounded by the two
Hilbert–Schmidt factors times the test operator norm. -/
theorem referenceLatticeChiral_trace_mul_integral_rankOne_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (X A : Matrix ι ι ℂ) (u v : α → EuclideanSpace ℂ ι)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hA : ∀ i j, A i j = ∫ x, u x i * v x j ∂μ) :
    ‖(X * A).trace‖ ≤ ‖X‖ *
      Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) := by
  have hnorm : Integrable (fun x => ‖u x‖ * ‖v x‖) μ :=
    hu.norm.integrable_mul hv.norm
  have hprod (i j : ι) : Integrable (fun x => u x i * v x j) μ := by
    apply hnorm.mono'
    · exact ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
        hu.aestronglyMeasurable).mul
        ((EuclideanSpace.proj j).continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable)
    · filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul (norm_coordinate_le (u x) i) (norm_coordinate_le (v x) j)
        (norm_nonneg _) (norm_nonneg _)
  let f := fun x => ∑ j, ∑ i, X j i * (u x i * v x j)
  have hf : Integrable f μ :=
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => (hprod i j).const_mul _
  have htrace : (X * A).trace = ∫ x, f x ∂μ := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, hA, f]
    rw [integral_finsetSum (f := fun j x => ∑ i, X j i * (u x i * v x j)) Finset.univ
      (fun j _ => integrable_finsetSum _ (fun i _ => (hprod i j).const_mul _))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum (f := fun i x => X j i * (u x i * v x j)) Finset.univ
      (fun i _ => (hprod i j).const_mul _)]
    simp only [integral_const_mul]
  have hpoint (x : α) : ‖f x‖ ≤ ‖X‖ * (‖u x‖ * ‖v x‖) := by
    let w := (EuclideanSpace.equiv ι ℂ).symm (X.mulVec (u x).ofLp)
    have he : f x = ∑ j, w j * v x j := by
      apply Finset.sum_congr rfl
      intro j _
      change (∑ i, X j i * (u x i * v x j)) = (∑ i, X j i * u x i) * v x j
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)
    rw [he]
    calc
      _ ≤ ‖w‖ * ‖v x‖ := norm_sum_coordinate_mul_le w (v x)
      _ ≤ (‖X‖ * ‖u x‖) * ‖v x‖ :=
        mul_le_mul_of_nonneg_right (X.l2_opNorm_mulVec (u x)) (norm_nonneg _)
      _ = _ := mul_assoc _ _ _
  have hCS : (∫ x, ‖u x‖ * ‖v x‖ ∂μ) ≤
      Real.sqrt (∫ x, ‖u x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖v x‖ ^ 2 ∂μ) := by
    have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (by simpa using hu) (by simpa using hv)
    simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h
  rw [htrace]
  calc
    _ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖X‖ * (‖u x‖ * ‖v x‖) ∂μ :=
      integral_mono hf.norm (hnorm.const_mul _) hpoint
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hCS (norm_nonneg _)

end TiltedIsing.Impl.RG
