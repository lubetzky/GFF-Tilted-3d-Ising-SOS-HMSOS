-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAverage
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineGram
import Mathlib.Tactic

/-! # Signed endpoint averages in a complete BBF row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory
open scoped BigOperators

private theorem wickResidualDet_continuous {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} {S : Finset (ForestPair V)} (hS : S ∈ wickSpanningTrees (V := V))
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (C : Matrix (Fin q) (Fin q) ℂ) :
    Continuous (fun t => (wickResidualMatrix S b w C t h).det) := by
  classical
  have hac := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp hS).1
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  unfold wickResidualMatrix
  exact (Complex.continuous_ofReal.comp
    ((continuous_forestInterpolation hac _ _).comp
      (continuous_forestEdgeParameters _ _ S))).mul continuous_const

/-- Independent finite signed sums at contracted endpoints act on the
actual BBF coefficient. In particular the sums commute with the cube
integral, while the selected tree, extraction and signs stay fixed. -/
theorem wickHistory_sum_channel {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    {A B : Type*} [Fintype A] [Fintype B] (c : Fin q → A → ℂ) (d : Fin q → B → ℂ)
    (G : Fin q → Fin q → A → B → ℂ) :
    (∑ x : Fin q → A, ∑ y : Fin q → B, ((∏ i, c i (x i)) * (∏ j, d j (y j))) *
      renormalizedVertexBBFChannel a (fun i j => G i j (x i) (y j)) h.1.val h.2.val) =
      renormalizedVertexBBFChannel a (fun i j => ∑ u, ∑ v, c i u * d j v * G i j u v)
        h.1.val h.2.val := by
  classical
  let S := h.1.val
  let U := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let F (C : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ) :=
    contractionCovarianceProduct C h.2.val *
      (wickResidualMatrix S a.blackVertex a.whiteVertex C t h.2.val).det
  let C (x : Fin q → A) (y : Fin q → B) : Matrix (Fin q) (Fin q) ℂ :=
    fun i j => G i j (x i) (y j)
  let E : Matrix (Fin q) (Fin q) ℂ := fun i j => ∑ u, ∑ v, c i u * d j v * G i j u v
  let W (x : Fin q → A) (y : Fin q → B) := (∏ i, c i (x i)) * (∏ j, d j (y j))
  let σ := a.wickSign * (contractionHistorySign h.2.val : ℂ)
  let e := (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
    (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))
  have hrow (M : Matrix (Fin q) (Fin q) ℂ) :
      renormalizedVertexBBFChannel a M h.1.val h.2.val = (σ * e) * (∫ t in U, F M t) := by
    unfold renormalizedVertexBBFChannel
    rw [show (∫ t in U, F M t) = contractionCovarianceProduct M h.2.val *
      (∫ t in U, (wickResidualMatrix S a.blackVertex a.whiteVertex M t h.2.val).det) from
        integral_const_mul _ _]
    dsimp only [σ, e, S, U]
    ring
  have hi (x : Fin q → A) (y : Fin q → B) :
      IntegrableOn (fun t => W x y * F (C x y) t) U := by
    apply Continuous.integrableOn_Icc
    exact continuous_const.mul (continuous_const.mul
      (wickResidualDet_continuous h.1.property a.blackVertex a.whiteVertex h.2.val _))
  have hpoint (t : S → ℝ) : (∑ x, ∑ y, W x y * F (C x y) t) = F E t := by
    apply wickHistory_sum_covariance_det h.2.val
    exact contractionHistory_le h.2.val
  change (∑ x, ∑ y, W x y * renormalizedVertexBBFChannel a (C x y) h.1.val h.2.val) = _
  simp only [hrow]
  calc
    _ = (σ * e) * ∑ x, ∑ y, ∫ t in U, W x y * F (C x y) t := by
      simp only [Finset.mul_sum, integral_const_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ac_rfl
    _ = (σ * e) * ∫ t in U, ∑ x, ∑ y, W x y * F (C x y) t := by
      rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      exact (integral_finsetSum _ (fun y _ => hi x y)).symm
    _ = _ := by
      simp only [hpoint]
      exact (hrow E).symm

end TiltedIsing.Impl.RG.Packet3
