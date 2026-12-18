-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarResidualUnitComparison
import Mathlib.Tactic

/-! # Restoring the residual Gram scale -/

public section
open MeasureTheory
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Scaling every covariance entry scales the residual integral by one
factor per uncontracted pair. -/
theorem referencePlanar_residualIntegral_smul
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length)
    (a : ℂ) (C : Matrix (Fin q) (Fin q) ℂ) :
    (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S b w (a • C) t h).det) =
    a ^ (q - S.toList.length) *
      ∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w C t h).det := by
  have hmat (t : S → ℝ) : wickResidualMatrix S b w (a • C) t h =
      a • wickResidualMatrix S b w C t h := by
    ext i j
    simp only [wickResidualMatrix, Matrix.smul_apply, smul_eq_mul]
    ring
  simp_rw [hmat, Matrix.det_smul, Fintype.card_fin]
  rw [integral_const_mul]

/-- A bound on normalized residuals transfers to the original matrices with
the precise power of the common positive Gram scale. -/
theorem referencePlanar_residualIntegral_smul_sub_le
    {V : Type*} [Fintype V] [LinearOrder V] {q : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length)
    (a e : ℝ) (ha : 0 ≤ a) (C D : Matrix (Fin q) (Fin q) ℂ)
    (he : ‖(∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w D t h).det) -
      (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w C t h).det)‖ ≤ e) :
    ‖(∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w ((a : ℂ) • D) t h).det) -
      (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix S b w ((a : ℂ) • C) t h).det)‖ ≤
      a ^ (q - S.toList.length) * e := by
  rw [referencePlanar_residualIntegral_smul, referencePlanar_residualIntegral_smul,
    ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg ha _)

end TiltedIsing.Impl.RG
