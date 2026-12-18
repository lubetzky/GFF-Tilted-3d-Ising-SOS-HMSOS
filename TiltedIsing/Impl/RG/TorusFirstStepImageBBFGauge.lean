-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates
import Mathlib.Tactic

/-! # Diagonal gauge factors at each signed BBF summand -/

public section

open MeasureTheory
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Grassmann

/-- A diagonal gauge on the original fast occurrences. -/
@[expose] def torusFirstStepImageGaugeMatrix {q : ℕ}
    (gB gW : Fin q → ℂ) (C : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  fun i j => gB i * C i j * gW j

private theorem gaugeMatrix_det {q : ℕ} (gB gW : Fin q → ℂ) (C : Matrix (Fin q) (Fin q) ℂ) :
    (torusFirstStepImageGaugeMatrix gB gW C).det = (∏ i, gB i) * C.det * (∏ j, gW j) := by
  have hm : torusFirstStepImageGaugeMatrix gB gW C = Matrix.diagonal gB * C * Matrix.diagonal gW := by
    ext i j
    simp [torusFirstStepImageGaugeMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]

/-- The tree-line product and the intact residual determinant use
disjoint original fast slots. Their gauge factors together use every
retained fast occurrence exactly once, for every contraction history. -/
theorem torusFirstStep_gauge_contractionResidual_det {q r : ℕ}
    (h : ContractionHistory q r) (gB gW : Fin q → ℂ)
    (C M : Matrix (Fin q) (Fin q) ℂ) :
    contractionCovarianceProduct (torusFirstStepImageGaugeMatrix gB gW C) h *
      ((torusFirstStepImageGaugeMatrix gB gW M).submatrix
        (contractionResidualBlack h) (contractionResidualWhite h)).det =
    ((∏ i, gB i) * ∏ j, gW j) * (contractionCovarianceProduct C h *
      (M.submatrix (contractionResidualBlack h) (contractionResidualWhite h)).det) := by
  induction r generalizing q with
  | zero =>
      simp only [contractionCovarianceProduct, one_mul]
      change (torusFirstStepImageGaugeMatrix gB gW M).det =
        ((∏ i, gB i) * ∏ j, gW j) * M.det
      rw [gaugeMatrix_det]
      ring
  | succ r ih =>
      cases q with
      | zero => exact h.elim
      | succ q =>
          obtain ⟨i, j, h⟩ := h
          let gB' := gB ∘ i.succAbove
          let gW' := gW ∘ j.succAbove
          let C' := C.submatrix i.succAbove j.succAbove
          let M' := M.submatrix i.succAbove j.succAbove
          let hfull : ContractionHistory (q + 1) (r + 1) := (i, j, h)
          have hres (K : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
              (K.submatrix (contractionResidualBlack hfull)
                (contractionResidualWhite hfull)).det =
              ((K.submatrix i.succAbove j.succAbove).submatrix
                (contractionResidualBlack h) (contractionResidualWhite h)).det := by
            let e := finCongr (Nat.succ_sub_succ_eq_sub q r).symm
            rw [← Matrix.det_submatrix_equiv_self e (K.submatrix
              (contractionResidualBlack hfull) (contractionResidualWhite hfull))]
            congr 1
          rw [hres (torusFirstStepImageGaugeMatrix gB gW M), hres M]
          change (gB i * C i j * gW j *
            contractionCovarianceProduct (torusFirstStepImageGaugeMatrix gB' gW' C') h) *
              ((torusFirstStepImageGaugeMatrix gB' gW' M').submatrix
                (contractionResidualBlack h) (contractionResidualWhite h)).det =
            ((∏ k, gB k) * ∏ l, gW l) * (C i j * contractionCovarianceProduct C' h *
              (M'.submatrix (contractionResidualBlack h) (contractionResidualWhite h)).det)
          rw [mul_assoc, ih h gB' gW' C' M',
            Fin.prod_univ_succAbove gB i, Fin.prod_univ_succAbove gW j]
          unfold gB' gW'
          simp only [Function.comp_apply]
          ring

/-- Diagonal gauges factor out of each signed BBF summand with its
forest integral and external ordering sign. The factors are indexed by
the actual retained fast and assigned external fields. -/
theorem torusFirstStep_bbfCoordinateSummand_gauge
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (C : Matrix (Fin q) (Fin q) ℂ) (gB gW : Fin q → ℂ)
    (e : Fin t → GeneratorSpace d) (g : Fin t → ℂ) (out : Fin (2 * d) → ℂ)
    (U : Finset (Fin (2 * d))) (S : Finset (ForestPair V))
    (h : ContractionHistory q S.toList.length) (label : Fin t → Fin (2 * d)) :
    torusFirstStepBBFCoordinateSummand a (torusFirstStepImageGaugeMatrix gB gW C)
      (fun j k => g j * e j k * out k) U S h label =
      (((∏ i, gB i) * ∏ j, gW j) * ((∏ j, g j) * ∏ j, out (label j))) *
        torusFirstStepBBFCoordinateSummand a C e U S h label := by
  let C' := torusFirstStepImageGaugeMatrix gB gW C
  let F := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
  let p := forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
  let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let det (K : Matrix (Fin q) (Fin q) ℂ) (s : S → ℝ) :=
    (wickResidualMatrix S a.blackVertex a.whiteVertex K s h).det
  let fast := (∏ i, gB i) * ∏ j, gW j
  have he (s : S → ℝ) :
      contractionCovarianceProduct C' h * det C' s =
        (fast * contractionCovarianceProduct C h) * det C s := by
    let M : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      (forestInterpolation F (p s) (a.blackVertex i) (a.whiteVertex j) : ℂ) * C i j
    have hM : ((torusFirstStepImageGaugeMatrix gB gW M).submatrix
        (contractionResidualBlack h) (contractionResidualWhite h)).det = det C' s := by
      congr 1
      ext i j
      simp only [wickResidualMatrix, C', Matrix.submatrix_apply,
        torusFirstStepImageGaugeMatrix, M, F, p]
      ring
    have hg := torusFirstStep_gauge_contractionResidual_det h gB gW C M
    rw [hM, ← mul_assoc] at hg
    exact hg
  have hI := setIntegral_congr_fun (μ := volume) (s := cube) measurableSet_Icc
    (fun s _ => he s)
  simp only [integral_const_mul] at hI
  unfold torusFirstStepBBFCoordinateSummand
  change (a.wickSign * (contractionHistorySign h : ℂ) * contractionCovarianceProduct C' h *
      (∫ s in cube, det C' s)) * (∏ j, g j * e j (label j) * out (label j)) * _ = _
  simp only [Finset.prod_mul_distrib]
  rw [mul_assoc (a.wickSign * _) (contractionCovarianceProduct C' h), hI]
  dsimp only [fast, det, cube]
  ring

end TiltedIsing.Impl.RG
