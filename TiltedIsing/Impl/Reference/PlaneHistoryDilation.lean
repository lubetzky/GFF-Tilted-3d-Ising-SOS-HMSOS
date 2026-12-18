-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePrescribedDilation
public import TiltedIsing.Impl.Reference.PlanePlacementDilation
import Mathlib.Tactic

/-! # Dyadic scaling of the signed plane history density -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann MeasureTheory
open scoped BigOperators

private theorem selectedProduct_mul_residual_factors {q r : ℕ}
    (H : ContractionHistory q r) (C : Matrix (Fin q) (Fin q) ℂ) (a b : Fin q → ℂ) :
    contractionCovarianceProduct (Matrix.of fun i k => a i * b k * C i k) H *
        ((∏ i, a (contractionResidualBlack H i)) * ∏ k, b (contractionResidualWhite H k)) =
      ((∏ i, a i) * ∏ k, b k) * contractionCovarianceProduct C H := by
  induction r generalizing q with
  | zero =>
    simp [contractionCovarianceProduct, contractionResidualBlack, contractionResidualWhite]
  | succ r ih =>
    cases q with
    | zero => exact nomatch H
    | succ q =>
      rcases H with ⟨i, k, H⟩
      let E : Fin (q - r) ≃ Fin (q + 1 - (r + 1)) :=
        finCongr (Nat.succ_sub_succ_eq_sub q r).symm
      let a' := a ∘ i.succAbove
      let b' := b ∘ k.succAbove
      let C' := C.submatrix i.succAbove k.succAbove
      let F := Matrix.of fun h l => a' h * b' l * C' h l
      change ((a i * b k * C i k) * contractionCovarianceProduct F H) *
        ((∏ h, a' (contractionResidualBlack H (E.symm h))) *
          ∏ l, b' (contractionResidualWhite H (E.symm l))) =
        _ * (C i k * contractionCovarianceProduct C' H)
      rw [← E.prod_comp (fun h => a' (contractionResidualBlack H (E.symm h))),
        ← E.prod_comp (fun l => b' (contractionResidualWhite H (E.symm l)))]
      simp only [Equiv.symm_apply_apply]
      calc
        _ = (a i * b k * C i k) * (contractionCovarianceProduct F H *
            ((∏ h, a' (contractionResidualBlack H h)) *
              ∏ l, b' (contractionResidualWhite H l))) := by ac_rfl
        _ = _ := by
          rw [show contractionCovarianceProduct F H * _ = _ from ih H C' a' b',
            Fin.prod_univ_succAbove a i, Fin.prod_univ_succAbove b k]
          dsimp only [a', b', Function.comp_apply]
          ac_rfl

/-- The full signed history is multiplied by one factor for each original
black and white occurrence. The residual determinant and the selected
tree product account for disjoint occurrences. -/
theorem nativePositionHistoryDensity_occurrenceFactors
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + t)) (C : Matrix (Fin q) (Fin q) ℂ)
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (a b : Fin q → ℂ) :
    nativePositionHistoryDensity A (Matrix.of fun i k => a i * b k * C i k) S H =
      ((∏ i, a i) * ∏ k, b k) * nativePositionHistoryDensity A C S H := by
  let a' i := a (contractionResidualBlack H i)
  let b' k := b (contractionResidualWhite H k)
  let F := Matrix.of fun i k => a i * b k * C i k
  have hdet (v : S → ℝ) :
      (wickResidualMatrix S A.blackVertex A.whiteVertex F v H).det =
        ((∏ i, a' i) * ∏ k, b' k) *
          (wickResidualMatrix S A.blackVertex A.whiteVertex C v H).det := by
    let M := wickResidualMatrix S A.blackVertex A.whiteVertex C v H
    have hM : wickResidualMatrix S A.blackVertex A.whiteVertex F v H =
        Matrix.of fun i k => a' i * b' k * M i k := by
      ext i k
      simp only [wickResidualMatrix, F, M, a', b', Matrix.of_apply]
      ring
    rw [hM]
    simp_rw [mul_assoc]
    change (Matrix.of fun i k => a' i * (Matrix.of fun i k => b' k * M i k) i k).det = _
    rw [Matrix.det_mul_column, Matrix.det_mul_row]
  change nativePositionHistoryDensity A F S H = _
  unfold nativePositionHistoryDensity
  simp_rw [hdet]
  rw [integral_const_mul]
  calc
    _ = (A.wickSign * (contractionHistorySign H : ℂ)) *
        (contractionCovarianceProduct F H * ((∏ i, a' i) * ∏ k, b' k)) *
        (∫ v in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S A.blackVertex A.whiteVertex C v H).det) := by ac_rfl
    _ = _ := by
      rw [selectedProduct_mul_residual_factors H C a b]
      ac_rfl

/-- At equal incoming ratios, the signed density at the next scale equals
the density on the halved positions times the engineering scaling for
each contracted line and each occurrence derivative. -/
theorem nativePositionHistoryDensity_succ_atRatio
    {V : Type*} [Fintype V] [LinearOrder V] {q t : ℕ}
    (A : GaussianOccurrenceFamily V (q + q + t))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ < 1)
    (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) :
    nativePositionHistoryDensity A
        (nativeSquarePlanarPlacementCovarianceAtRatio D z (j + 1) χ ψ u v d e) S H =
      (1 / 2 : ℂ) ^ (q + (∑ i, ((d i).count 0 + (d i).count 1)) +
        ∑ k, ((e k).count 0 + (e k).count 1)) *
        nativePositionHistoryDensity A (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ
          (fun l => (1 / 2 : ℝ) • u l) (fun l => (1 / 2 : ℝ) • v l) d e) S H := by
  let a (i : Fin q) := (1 / 2 : ℂ) ^ (1 + ((d i).count 0 + (d i).count 1))
  let b (k : Fin q) := (1 / 2 : ℂ) ^ ((e k).count 0 + (e k).count 1)
  let C := nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ
    (fun l => (1 / 2 : ℝ) • u l) (fun l => (1 / 2 : ℝ) • v l) d e
  have hC : nativeSquarePlanarPlacementCovarianceAtRatio D z (j + 1) χ ψ u v d e =
      Matrix.of fun i k => a i * b k * C i k := by
    ext i k
    rw [nativeSquarePlanarPlacementCovarianceAtRatio_succ D z j hz,
      Matrix.of_apply]
    dsimp only [a, b, C]
    rw [← pow_add]
    congr 2
    omega
  rw [hC, nativePositionHistoryDensity_occurrenceFactors]
  dsimp only [a, b]
  simp only [Finset.prod_pow_eq_pow_sum, ← pow_add, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id, mul_one]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
