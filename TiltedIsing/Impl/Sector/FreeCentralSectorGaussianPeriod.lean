-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorPrecision

/-! # The winding quadratic in conformal coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Matrix

noncomputable section

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- The winding scale has determinant one, including for either
ordering of the period generators. -/
theorem freeSectorGaussianScale_det (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    (freeSectorGaussianScale T ρ).det = 1 := by
  let B := T.basis
  let C : Mat := !![(B.a : ℝ), (B.b : ℝ); (B.c : ℝ), (B.d : ℝ)]
  let A : Mat := !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂]
  let H := freeSectorNodeHessian ρ
  have hH : 0 < H.det := (freeSectorNodeHessian_posDef ρ).det_pos
  have hCA : C * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C, A, B, Matrix.mul_apply, Fin.sum_univ_two, T.basis.left₁₁,
        T.basis.left₁₂, T.basis.left₂₁, T.basis.left₂₂]
  have hd : C.det * A.det = 1 := by rw [← Matrix.det_mul, hCA, Matrix.det_one]
  have hV : freeSectorVolume T = |C.det| := by
    rw [freeSectorVolume_eq_abs_det, show C.det = _ from Matrix.det_fin_two_of ..]
  change (((freeSectorVolume T / Real.sqrt H.det) • (A * H * A.transpose)) : Mat).det = 1
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hV, div_pow, sq_abs, Real.sq_sqrt hH.le]
  calc
    _ = (C.det * A.det) ^ 2 := by field_simp [hH.ne']
    _ = 1 := by rw [hd, one_pow]

/-- The winding scale is symmetric in the project period coordinates. -/
theorem freeSectorGaussianScale_transpose (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    (freeSectorGaussianScale T ρ).transpose = freeSectorGaussianScale T ρ := by
  have hH : (freeSectorNodeHessian ρ).transpose = freeSectorNodeHessian ρ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [freeSectorGaussianScale, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hH, Matrix.mul_assoc]

/-- The conformal shape belongs to the upper half-plane at each
torus and liquid density. -/
theorem freeSectorConformalShape_im_pos (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    0 < (freeSectorConformalShape T ρ).im := by
  obtain ⟨S, _, hpos, hmem⟩ := freeSectorConformalShape_mem_compact
    {ρ} isCompact_singleton (rgTorusShapeNorm T)
  exact hpos _ (hmem T le_rfl ρ rfl)

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`], KSW (12) and (33).
The real quadratic form in the theta Gaussian agrees with the winding
precision, up to its factor of pi. The coordinates are those of the
project period basis, with no restriction on its determinant sign. -/
theorem freeSectorPrecision_quadratic_eq_conformal (T : RGTorusShape)
    (ρ : OpenDensitySimplex) (x y : ℝ) :
    let τ := freeSectorConformalShape T ρ
    let u : Fin 2 → ℝ := ![x, y]
    u ⬝ᵥ (freeSectorPrecision T ρ *ᵥ u) =
      Real.pi * (τ.im * y ^ 2 + (x + τ.re * y) ^ 2 / τ.im) := by
  let M := freeSectorGaussianScale T ρ
  let τ := freeSectorConformalShape T ρ
  let u : Fin 2 → ℝ := ![x, y]
  have hd : M.det = 1 := freeSectorGaussianScale_det T ρ
  have hc : M 1 1 ≠ 0 := by
    intro h
    have hp := freeSectorConformalShape_im_pos T ρ
    change 0 < (freeSectorScaleConformalShape M).im at hp
    simp [freeSectorScaleConformalShape, h] at hp
  have hr : τ.re = -(M 0 1) / (M 1 1) := by
    change ((-(M 0 1 : ℂ) + Complex.I * (Real.sqrt M.det : ℂ)) / (M 1 1 : ℂ)).re = _
    rw [Complex.div_ofReal_re]
    simp
  have hi : τ.im = 1 / (M 1 1) := by
    change ((-(M 0 1 : ℂ) + Complex.I * (Real.sqrt M.det : ℂ)) / (M 1 1 : ℂ)).im = _
    rw [Complex.div_ofReal_im, hd]
    simp
  have hb : M 1 0 = M 0 1 :=
    congrArg (fun M : Mat => M 0 1) (freeSectorGaussianScale_transpose T ρ)
  have ha : ((M 0 1) ^ 2 + 1) / (M 1 1) = M 0 0 := by
    apply (div_eq_iff hc).2
    rw [Matrix.det_fin_two, hb] at hd
    nlinarith only [hd]
  change u ⬝ᵥ ((Real.pi • M⁻¹) *ᵥ u) = _
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.inv_def, hd, Ring.inverse_one,
    one_smul, Matrix.adjugate_fin_two, hr, hi]
  simp only [u, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.of_apply,
    smul_eq_mul, hb]
  rw [← ha]
  field_simp [hc]
  ring

end

end TiltedIsing.Impl.RG

end
