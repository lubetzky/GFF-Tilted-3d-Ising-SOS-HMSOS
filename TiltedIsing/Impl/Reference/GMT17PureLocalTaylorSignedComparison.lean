-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationNode
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Instances.Matrix

/-! # Signed subtraction on the actual BBF history index

Both the torus term and its comparison are taken with the exterior
ordering and cofactor signs of the same actual occurrence family.
This supplies the signed identity before the positive finite-size
estimate of GMT20 Appendix B (arXiv:1904.07526).
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Both factors of the actual BBF history sign have unit norm. -/
theorem norm_actualWickHistorySign_eq_one {r q t n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t)) (h : ContractionHistory q n) :
    ‖a.wickSign * (contractionHistorySign h : ℂ)‖ = 1 := by
  obtain ⟨u, hu⟩ := a.wickSign_is_unit_sign
  rw [hu, norm_mul]
  rcases Int.units_eq_one_or u with h₁ | h₁ <;>
    rcases Int.units_eq_one_or (contractionHistorySign h) with h₂ | h₂ <;> simp [h₁, h₂]

private theorem continuous_wickResidualDet {r q : ℕ}
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → Fin (r+1)) (C : Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q S.toList.length) :
    Continuous (fun u => (wickResidualMatrix S b w C u h).det) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  unfold wickResidualMatrix
  exact (Complex.continuous_ofReal.comp
    ((continuous_forestInterpolation (wickSpanningTrees_isTree hS).isAcyclic _ _).comp
      (continuous_forestEdgeParameters _ _ S))).mul continuous_const

/-- Subtracting a companion on the actual Wick history carrier gives
the signed integral of the pointwise defect times the retained word. -/
theorem gaussianCovarianceJointCumulant_sub_eq_historyDefect_of_integrable
    {r q t m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (heven : ∀ i, Even (a.words i).length)
    (P : ∀ S : Finset (ForestPair (Fin (r+1))), ContractionHistory q S.toList.length →
      (S → ℝ) → ℂ)
    (hP : ∀ S ∈ wickSpanningTrees, ∀ h ∈ compatibleContractionHistories S.toList
      a.blackVertex a.whiteVertex,
      IntegrableOn (P S h) (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1))) :
    let X := ExteriorAlgebra.ιMulti ℂ t e
    let F (S : Finset (ForestPair (Fin (r+1)))) (h : ContractionHistory q S.toList.length)
        (u : S → ℝ) :=
      (wickResidualMatrix S a.blackVertex a.whiteVertex (C.submatrix b w) u h).det *
        contractionCovarianceProduct (C.submatrix b w) h
    let sign {S : Finset (ForestPair (Fin (r+1)))} (h : ContractionHistory q S.toList.length) :=
      a.wickSign * (contractionHistorySign h : ℂ)
    gaussianCovarianceJointCumulant C (a.insertion (gaussianPhysicalSourceVectors b w e)) -
      (∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        sign h * ∫ u in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1), P S h u) • X =
      (∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        sign h * ∫ u in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1), F S h u - P S h u) • X := by
  classical
  intro X F sign
  rw [a.physical_tree_expansion b w e C heven]
  change (∑ S ∈ wickSpanningTrees, ∑ h ∈ compatibleContractionHistories S.toList
    a.blackVertex a.whiteVertex, (sign h *
      contractionCovarianceProduct (C.submatrix b w) h *
      ∫ u in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S a.blackVertex a.whiteVertex (C.submatrix b w) u h).det) • X) - _ = _
  simp only [← Finset.sum_smul, ← sub_smul, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun h hh => ?_
  have hcF : Continuous (F S h) :=
    (continuous_wickResidualDet S hS a.blackVertex a.whiteVertex (C.submatrix b w) h).mul
      continuous_const
  have hF : IntegrableOn (F S h) (Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)) :=
    hcF.continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_sub hF (hP S hS h hh)]
  unfold F
  rw [integral_mul_const]
  ring

end TiltedIsing.Impl.Reference.SiteCluster
