-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineSpatial

import TiltedIsing.Impl.RG.CommonSignedTreeMarksWickUnits
import Mathlib.Tactic

/-! # Undoing the covariance normalization at a marked sine row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory Grassmann
open scoped BigOperators ENNReal

/-- The positive history integral restores the same external factors
for every selected line or residual entry mark. The interpolation
parameters and the degree reserve stay fixed. -/
theorem wickSineNormalizedMarkMass_with_slot_factors {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C dC : Matrix (Fin q) (Fin q) ℂ) (u v : Fin q → ℂ) (N : ℕ) :
    wickSineNormalizedMarkMass d h
        (Matrix.of fun i j => u i * v j * C i j)
        (Matrix.of fun i j => u i * v j * dC i j) N =
      ENNReal.ofReal ‖(∏ i, u i) * ∏ j, v j‖ * wickSineNormalizedMarkMass d h C dC N := by
  let w := ‖(∏ i, u i) * ∏ j, v j‖
  let F (t : h.1.val → ℝ) := (4 / 5 : ℝ) ^ N *
    jetWickHistoryAbsoluteMarks h.1.val d.blackVertex d.whiteVertex C dC t h.2.val
  let A := Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1)
  unfold wickSineNormalizedMarkMass
  calc
    _ = ∫⁻ t in A, ENNReal.ofReal w * ENNReal.ofReal (F t) := by
      apply lintegral_congr
      intro t
      rw [jetWickHistoryAbsoluteMarks_with_slot_factors, ← ENNReal.ofReal_mul (show 0 ≤ w from norm_nonneg _)]
      congr 1
      dsimp only [F, w]
      ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The normalized spatial bound uses one shell factor per contracted
pair and one derivative or displacement factor per slot. Restoring
these factors leaves the actual marked sine covariance matrices. -/
theorem wickSineNormalizedMarkMass_raw_sine {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    {s cΓ R : ℝ} (hs : 0 < s) (hΓ : 0 < cΓ) (hR : 0 < R)
    (a b : Fin q → Option (Fin 2)) (x y : Fin q → JetLeg × Pt) (N : ℕ) :
    let C := sineMarkUnitMatrix g s cΓ R a b x y
    let dC := sineMarkUnitMatrix dg s cΓ R a b x y
    let f i := (a i).elim 1 (fun _ => R) * s ^ (x i).1.2.order
    let f' j := (b j).elim 1 (fun _ => R) * s ^ (y j).1.2.order
    wickSineNormalizedMarkMass d h
        (fun i j => sineWickCovariance g (a i) (b j) (x i) (y j))
        (fun i j => sineWickCovariance dg (a i) (b j) (x i) (y j)) N =
      ENNReal.ofReal ((cΓ * s) ^ q * ((∏ i, f i) * ∏ j, f' j)) *
        wickSineNormalizedMarkMass d h C dC N := by
  intro C dC f f'
  let v := Real.sqrt (cΓ * s)
  have hv : 0 < v := Real.sqrt_pos.2 (mul_pos hΓ hs)
  have hf i : 0 < f i :=
    mul_pos (by cases a i <;> simp [hR]) (pow_pos hs _)
  have hf' j : 0 < f' j :=
    mul_pos (by cases b j <;> simp [hR]) (pow_pos hs _)
  let u i : ℂ := (v * f i : ℝ)
  let u' j : ℂ := (v * f' j : ℝ)
  have hmatrix (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) :
      (fun i j => sineWickCovariance G (a i) (b j) (x i) (y j)) =
        Matrix.of fun i j => u i * u' j * sineMarkUnitMatrix G s cΓ R a b x y i j := by
    ext i j
    have hu : u i ≠ 0 := by
      change ((v * f i : ℝ) : ℂ) ≠ 0
      exact_mod_cast (mul_pos hv (hf i)).ne'
    have hu' : u' j ≠ 0 := by
      change ((v * f' j : ℝ) : ℂ) ≠ 0
      exact_mod_cast (mul_pos hv (hf' j)).ne'
    change _ = u i * u' j * (sineWickCovariance G (a i) (b j) (x i) (y j) /
      ((v * f i * (v * f' j) : ℝ) : ℂ))
    rw [Complex.ofReal_mul]
    change _ = u i * u' j * (sineWickCovariance G (a i) (b j) (x i) (y j) / (u i * u' j))
    field_simp [hu, hu']
  have hnorm : ‖(∏ i, u i) * ∏ j, u' j‖ =
      (cΓ * s) ^ q * ((∏ i, f i) * ∏ j, f' j) := by
    rw [norm_mul, norm_prod, norm_prod]
    have h₁ (i : Fin q) : ‖u i‖ = v * f i :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg (mul_nonneg hv.le (hf i).le))
    have h₂ (i : Fin q) : ‖u' i‖ = v * f' i :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg (mul_nonneg hv.le (hf' i).le))
    simp_rw [h₁, h₂]
    have hp (f : Fin q → ℝ) : (∏ i, v * f i) = v ^ q * ∏ i, f i := by
      rw [Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hp f, hp f', mul_mul_mul_comm, ← mul_pow,
      show v * v = cΓ * s from Real.mul_self_sqrt (mul_nonneg hΓ.le hs.le)]
  rw [hmatrix g, hmatrix dg, wickSineNormalizedMarkMass_with_slot_factors, hnorm]

end TiltedIsing.Impl.RG.Packet3
