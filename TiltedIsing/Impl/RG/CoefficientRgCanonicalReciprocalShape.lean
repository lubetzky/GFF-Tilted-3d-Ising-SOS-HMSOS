-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalReciprocalParallelograms
import Mathlib.Tactic

/-! # Bounded-shape constants for the physical reciprocal cells -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Metric

/-- In dual coordinates the period matrix is the transpose of the
displayed direct basis, with the same determinant. -/
theorem coefficientRgPeriodPairing_det (B : RGPeriodBasis) :
    LinearMap.det (coefficientRgPeriodPairing B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      (B.a : ℝ) * B.d - (B.b : ℝ) * B.c := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, coefficientRgPeriodPairing, mul_comm]

private theorem abs_le_rgMatrixFrobenius (a b c d : ℝ) :
    |a| ≤ rgMatrixFrobenius a b c d ∧ |b| ≤ rgMatrixFrobenius a b c d ∧
      |c| ≤ rgMatrixFrobenius a b c d ∧ |d| ≤ rgMatrixFrobenius a b c d := by
  unfold rgMatrixFrobenius
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
  constructor
  · rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
  · rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]

/-- A shape bound controls the physical mesh and the mesh-to-area ratio
simultaneously. The common mesh radius is `2π C / N`. The cell area is
its physical Lebesgue area, as used in the unnormalized quadrature
(Definition 4.3 [`def:rg-admissible`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem coefficientRgReciprocalCell_bounded_shape (T : RGTorusShape)
    {C : ℝ} (hC : 0 < C) (hshape : rgTorusShapeNorm T ≤ C) (p : ℝ × ℝ) :
    let N : ℝ := ((T.scale : ℕ) : ℝ)
    let δ := 2 * Real.pi * C / N
    let A := volume.real (coefficientRgReciprocalCell T.basis p)
    0 < A ∧ (∀ x ∈ coefficientRgReciprocalCell T.basis p, dist x p ≤ δ) ∧
      δ ^ 2 / A ≤ 2 * C ^ 4 := by
  intro N δ A
  let B := T.basis
  let U := coefficientRgPeriodPairing B
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hshape' :
      rgMatrixFrobenius (B.a / N) (B.b / N) (B.c / N) (B.d / N) +
        rgMatrixFrobenius (N * B.i₁₁) (N * B.i₁₂) (N * B.i₂₁) (N * B.i₂₂) ≤ C := hshape
  have hL : rgMatrixFrobenius (B.a / N) (B.b / N) (B.c / N) (B.d / N) ≤ C :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hshape'
  have hR : rgMatrixFrobenius (N * B.i₁₁) (N * B.i₁₂) (N * B.i₂₁) (N * B.i₂₂) ≤ C :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hshape'
  have hscale {u : ℝ} (hu : |u / N| ≤ C) : |u| ≤ C * N := by
    rw [abs_div, abs_of_pos hN] at hu
    exact (div_le_iff₀ hN).mp hu
  have hinv {u : ℝ} (hu : |N * u| ≤ C) : |u| ≤ C / N := by
    rw [abs_mul, abs_of_pos hN, mul_comm] at hu
    exact (le_div_iff₀ hN).mpr hu
  obtain ⟨ha, hb, hc, hd⟩ := abs_le_rgMatrixFrobenius (B.a / N) (B.b / N) (B.c / N) (B.d / N)
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    abs_le_rgMatrixFrobenius (N * B.i₁₁) (N * B.i₁₂) (N * B.i₂₁) (N * B.i₂₂)
  have hrow (x : ℝ × ℝ) {a b : ℝ} (ha' : |a| ≤ C / N) (hb' : |b| ≤ C / N) :
      |x.1 * a + x.2 * b| ≤ (2 * (C / N)) * ‖x‖ := by
    have hx₁ : |x.1| ≤ ‖x‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
    have hx₂ : |x.2| ≤ ‖x‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul hx₁ ha' (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul hx₂ hb' (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)
  have hop : ‖U.symm.toContinuousLinearMap‖ ≤ 2 * (C / N) := by
    apply U.symm.toContinuousLinearMap.opNorm_le_bound (by positivity)
    intro x
    change ‖(x.1 * B.i₁₁ + x.2 * B.i₂₁, x.1 * B.i₁₂ + x.2 * B.i₂₂)‖ ≤ _
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨hrow x (hinv (h₁.trans hR)) (hinv (h₃.trans hR)),
      hrow x (hinv (h₂.trans hR)) (hinv (h₄.trans hR))⟩
  let J := LinearMap.det (U : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
  have hJ : J ≠ 0 := (LinearEquiv.isUnit_det' U.toLinearEquiv).ne_zero
  have hJle : |J| ≤ 2 * (C * N) ^ 2 := by
    rw [show J = (B.a : ℝ) * B.d - (B.b : ℝ) * B.c from coefficientRgPeriodPairing_det B]
    have htri := abs_add_le ((B.a : ℝ) * B.d) (-((B.b : ℝ) * B.c))
    rw [← sub_eq_add_neg, abs_neg] at htri
    refine htri.trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add
      (mul_le_mul (hscale (ha.trans hL)) (hscale (hd.trans hL)) (abs_nonneg _) (by positivity))
      (mul_le_mul (hscale (hb.trans hL)) (hscale (hc.trans hL)) (abs_nonneg _) (by positivity))).trans_eq
        (by ring)
  have hA : A = (2 * Real.pi) ^ 2 / |J| := by
    rw [show A = volume.real (coefficientRgReciprocalCell B p) from rfl,
      coefficientRgReciprocalCell_measureReal B p]
    change |LinearMap.det (U.toLinearEquiv.symm : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))| * _ = _
    rw [LinearEquiv.det_coe_symm, abs_inv, div_eq_mul_inv, mul_comm]
  refine ⟨by rw [hA]; exact div_pos (by positivity) (abs_pos.mpr hJ), ?_, ?_⟩
  · intro x hx
    exact (coefficientRgReciprocalCell_dist_le B hx).trans
      ((mul_le_mul_of_nonneg_right hop Real.pi_pos.le).trans_eq (by dsimp [δ]; ring))
  · rw [hA, div_div_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < (2 * Real.pi) ^ 2)).mpr
    calc
      δ ^ 2 * |J| ≤ δ ^ 2 * (2 * (C * N) ^ 2) := mul_le_mul_of_nonneg_left hJle (sq_nonneg _)
      _ = 2 * C ^ 4 * (2 * Real.pi) ^ 2 := by dsimp [δ]; field_simp

end TiltedIsing.Impl.RG
