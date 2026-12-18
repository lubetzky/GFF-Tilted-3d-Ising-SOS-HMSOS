-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVUnaryChange
import Mathlib.Tactic

/-! # Correction rows of the original UV residual determinant -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory

private theorem det_piecewise_univ {n : ℕ} (A Δ : Matrix (Fin n) (Fin n) ℂ) :
    (A + Δ).det = ∑ U : Finset (Fin n), (Matrix.of (U.piecewise Δ A)).det := by
  rw [add_comm]
  exact Matrix.detRowAlternating.map_add_univ Δ A

private theorem det_piecewise_singleton {n : ℕ} (A Δ : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) :
    (Matrix.of (({i} : Finset (Fin n)).piecewise Δ A)).det =
      ∑ j, Δ i j * A.adjugate j i := by
  have hu : Matrix.of (({i} : Finset (Fin n)).piecewise Δ A) = A.updateRow i (Δ i) :=
    Finset.piecewise_singleton (fun a b => Δ a b) (fun a b => A a b) i
  rw [hu, Matrix.det_eq_sum_mul_adjugate_row _ i]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.updateRow_self]
  congr 1
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  congr 1
  ext a b
  by_cases ha : a = i
  · subst a
    simp
  · simp [Matrix.updateRow_ne, ha]

/-- The residual integral on the original history and forest cube with
correction covariance on exactly the indicated black rows. -/
@[expose] noncomputable def uvResidualCorrectionIntegral
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (A Δ : Matrix (Fin q) (Fin q) ℂ)
    (U : Finset (Fin (q - S.toList.length))) : ℂ :=
  ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (Matrix.of (U.piecewise (wickResidualMatrix S b w Δ t h)
      (wickResidualMatrix S b w A t h))).det

/-- Expand the residual integral over correction rows at a fixed
original UV history. Forest interpolation is applied to each entry
before the row split. The singleton term uses the original column
occurrence and its signed fast cofactor. -/
theorem outerResidualIntegral_add_eq_correctionRows
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length)
    (A Δ : Matrix (Fin q) (Fin q) ℂ) :
    outerResidualIntegral S b w h (A + Δ) =
      ∑ U, uvResidualCorrectionIntegral S b w h A Δ U := by
  let I := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let M (C : Matrix (Fin q) (Fin q) ℂ) (t : S → ℝ) := wickResidualMatrix S b w C t h
  let f (U : Finset (Fin (q - S.toList.length))) (t : S → ℝ) := (Matrix.of (U.piecewise (M Δ t) (M A t))).det
  have hadd (t : S → ℝ) : M (A + Δ) t = M A t + M Δ t := by
    ext i j
    simp only [M, wickResidualMatrix, Matrix.add_apply, mul_add]
  have hac := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp hS).1
  have hentry (C : Matrix (Fin q) (Fin q) ℂ) (i j : Fin (q - S.toList.length)) :
      Continuous (fun t : S → ℝ => M C t i j) := by
    exact (Complex.continuous_ofReal.comp
      ((continuous_forestInterpolation hac (b (contractionResidualBlack h i))
        (w (contractionResidualWhite h j))).comp
        (continuous_forestEdgeParameters _ _ S))).mul continuous_const
  have hint (U) : IntegrableOn (f U) I := by
    apply Continuous.integrableOn_Icc
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    by_cases hi : i ∈ U
    · simpa only [f, Matrix.of_apply, Finset.piecewise, ite_eq_left hi] using hentry Δ i j
    · simpa only [f, Matrix.of_apply, Finset.piecewise, ite_eq_right hi] using hentry A i j
  change (∫ t in I, (M (A + Δ) t).det) = ∑ U, ∫ t in I, f U t
  calc
    _ = ∫ t in I, ∑ U, f U t :=
      integral_congr_ae (Filter.Eventually.of_forall fun t => by
        rw [hadd, det_piecewise_univ])
    _ = _ := integral_finsetSum Finset.univ (fun U _ => hint U)

/-- The carry in the row expansion is the original fast residual. -/
theorem uvResidualCorrectionIntegral_empty
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (A Δ : Matrix (Fin q) (Fin q) ℂ) :
    uvResidualCorrectionIntegral S b w h A Δ ∅ = outerResidualIntegral S b w h A := by
  unfold uvResidualCorrectionIntegral outerResidualIntegral
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
    apply congrArg Matrix.det
    ext i j
    change (if i ∈ (∅ : Finset (Fin (q - S.toList.length))) then
      wickResidualMatrix S b w Δ t h i j else wickResidualMatrix S b w A t h i j) = _
    simp only [Finset.notMem_empty, ite_false])

/-- A singleton correction consists of one lower pairing and the
signed fast minor at the remaining occurrences. -/
theorem uvResidualCorrectionIntegral_singleton
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (A Δ : Matrix (Fin q) (Fin q) ℂ)
    (i : Fin (q - S.toList.length)) :
    uvResidualCorrectionIntegral S b w h A Δ {i} =
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        ∑ j, wickResidualMatrix S b w Δ t h i j *
          (wickResidualMatrix S b w A t h).adjugate j i := by
  exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
    det_piecewise_singleton (wickResidualMatrix S b w A t h)
      (wickResidualMatrix S b w Δ t h) i)

end TiltedIsing.Impl.RG.Packet3
