-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellCovariance
import TiltedIsing.Impl.RG.FirstTreesCumulant
import Mathlib.Tactic

/-! # Small-momentum gain of the retained Taylor factors

At the four antiperiodic corner momenta, derivatives on the retained
Taylor fields give the corresponding powers of the inverse rescaled
side length. This is the sampling part of the localization gain and GMT20 Appendix B (arXiv:1904.07526).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

private theorem planeNorm_corner_le {L : ℝ} (hL : 0 < L) (n : ℤ × ℤ)
    (hn : n ∈ ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ))) :
    planeNorm (adaptedMode L n) ≤ 2 * Real.pi / L := by
  have hπ : 0 < Real.pi / L := div_pos Real.pi_pos hL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have hsq : (adaptedMode L n).1^2 + (adaptedMode L n).2^2 = 2 * (Real.pi / L)^2 := by
    rcases hn with rfl | rfl | rfl | rfl <;> simp [adaptedMode] <;> field_simp <;> ring
  rw [planeNorm, hsq, Real.sqrt_le_left (by positivity)]
  rw [mul_div_assoc, mul_pow]
  nlinarith [sq_nonneg (Real.pi / L)]

/-- At the sampled corners, a retained word with derivative degree at
least `gain` enjoys that many powers of the inverse rescaled side
length in addition to its usual derivative scaling. -/
theorem norm_taylorJetMultiplier_product_corners_le_of_gain
    {L : ℝ} (hL : 0 < L) (k : ℕ) (hsize : 2 * Real.pi * (2 : ℝ)^k ≤ L)
    {ι : Type*} [Fintype ι] (n : ι → ℤ × ℤ) (o : ι → TaylorJetOrder)
    (hn : ∀ i, n i ∈ ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ)))
    (gain : ℕ) (hg : gain ≤ ∑ i, taylorJetDegree (o i)) :
    (∏ i, ‖taylorJetMultiplier (o i) (adaptedMode L (n i))‖) ≤
      (((2 : ℝ)^k)⁻¹)^(∑ i, taylorJetDegree (o i)) * (2 * Real.pi * 2^k / L)^gain := by
  let s := ((2 : ℝ)^k)⁻¹
  let R := 2 * Real.pi * (2 : ℝ)^k / L
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR1 : R ≤ 1 := (div_le_one hL).mpr hsize
  have hcoord (i) : planeNorm (adaptedMode L (n i)) ≤ s * R := by
    have h := planeNorm_corner_le hL (n i) (hn i)
    have heq : s * R = 2 * Real.pi / L := by
      dsimp [s, R]
      field_simp
    rwa [heq]
  calc
    _ ≤ ∏ i, (s * R) ^ taylorJetDegree (o i) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun i _ => norm_taylorJetMultiplier_le_of_planeNorm_le (hcoord i) (o i))
    _ = s^(∑ i, taylorJetDegree (o i)) * R^(∑ i, taylorJetDegree (o i)) := by
      rw [Finset.prod_pow_eq_pow_sum, mul_pow]
    _ ≤ s^(∑ i, taylorJetDegree (o i)) * R^gain :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR hR1 hg) (by dsimp [s]; positivity)

/-- The alternating corner readout retains the Taylor gain even when
the requested momenta coincide. Each row is one retained occurrence,
and the factorial counts the terms of its exterior determinant. -/
theorem norm_taylorCornerReadout_det_le_of_gain
    {L : ℝ} (hL : 0 < L) (k : ℕ) (hsize : 2 * Real.pi * (2 : ℝ)^k ≤ L)
    {m : ℕ} (F : Matrix (Fin m) (Fin m) ℂ)
    (n : Fin m → Fin m → ℤ × ℤ) (o : Fin m → TaylorJetOrder)
    (hn : ∀ i j, n i j ∈ ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ)))
    {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ i j, ‖F i j‖ ≤ A * ‖taylorJetMultiplier (o i) (adaptedMode L (n i j))‖)
    (gain : ℕ) (hg : gain ≤ ∑ i, taylorJetDegree (o i)) :
    ‖F.det‖ ≤ (m.factorial : ℝ) * A^m *
      ((((2 : ℝ)^k)⁻¹)^(∑ i, taylorJetDegree (o i)) * (2 * Real.pi * 2^k / L)^gain) := by
  classical
  let B := (((2 : ℝ)^k)⁻¹)^(∑ i, taylorJetDegree (o i)) * (2 * Real.pi * 2^k / L)^gain
  rw [← Matrix.det_transpose F, Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), A^m * B := by
      apply Finset.sum_le_sum
      intro σ _
      simp only [norm_mul, firstTree_unitSign_norm, one_mul, norm_prod, Matrix.transpose_apply]
      calc
        _ ≤ ∏ i, (A * ‖taylorJetMultiplier (o i) (adaptedMode L (n i (σ i)))‖) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hF i (σ i))
        _ = A^m * ∏ i, ‖taylorJetMultiplier (o i) (adaptedMode L (n i (σ i)))‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ A^m * B := mul_le_mul_of_nonneg_left
          (norm_taylorJetMultiplier_product_corners_le_of_gain hL k hsize
            (fun i => n i (σ i)) o (fun i => hn i (σ i)) gain hg) (pow_nonneg hA _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end TiltedIsing.Impl.Reference.GMT20Parameters
