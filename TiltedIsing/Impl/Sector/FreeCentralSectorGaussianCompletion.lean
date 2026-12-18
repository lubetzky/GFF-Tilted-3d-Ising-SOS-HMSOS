-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorGaussianShift
public import TiltedIsing.Impl.Sector.FreeCentralSectorCenterTilt

import TiltedIsing.Impl.Sector.FreeCentralSectorGaussianPeriod

/-! # Completion of the square for the centered winding transform -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge Matrix

noncomputable section

private theorem gaussianTiltCenter_vector (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (t : ℝ × ℝ) :
    let m := freeSectorGaussianTiltCenter T ρ t
    ![m.1, m.2] = Real.pi⁻¹ • (freeSectorGaussianScale T ρ *ᵥ ![t.1, t.2]) := by
  ext i
  fin_cases i <;> simp [freeSectorGaussianTiltCenter, div_eq_mul_inv, mul_comm]

private theorem precision_mulVec_tiltCenter (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (t : ℝ × ℝ) :
    let m := freeSectorGaussianTiltCenter T ρ t
    freeSectorPrecision T ρ *ᵥ ![m.1, m.2] = ![t.1, t.2] := by
  let S := freeSectorGaussianScale T ρ
  have hd : IsUnit S.det := by rw [freeSectorGaussianScale_det]; exact isUnit_one
  dsimp only
  rw [gaussianTiltCenter_vector T ρ t, freeSectorPrecision, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hd, Matrix.one_mulVec,
    mul_inv_cancel₀ Real.pi_ne_zero, one_smul]

private theorem precision_transpose (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    (freeSectorPrecision T ρ).transpose = freeSectorPrecision T ρ := by
  simp only [freeSectorPrecision, Matrix.transpose_smul, Matrix.transpose_nonsing_inv,
    freeSectorGaussianScale_transpose]

private theorem dotProduct_precision_comm (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (x y : Fin 2 → ℝ) :
    x ⬝ᵥ (freeSectorPrecision T ρ *ᵥ y) = y ⬝ᵥ (freeSectorPrecision T ρ *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec x, ← Matrix.mulVec_transpose, precision_transpose, dotProduct_comm]

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Completing the square turns the
centered Gaussian transform into a Gaussian lattice sum at its linear
tilt displacement, times the quadratic bulk multiplier. -/
theorem freeSectorGaussianSum_eq_exp_mul_shifted (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (t : ℝ × ℝ) :
    let v : Fin 2 → ℝ := ![t.1, t.2]
    freeSectorGaussianSum T ρ t =
      Real.exp ((v ⬝ᵥ (freeSectorGaussianScale T ρ *ᵥ v)) / (2 * Real.pi)) *
        freeSectorShiftedGaussianSum T ρ (freeSectorGaussianTiltCenter T ρ t) := by
  let v : Fin 2 → ℝ := ![t.1, t.2]
  let Q := freeSectorPrecision T ρ
  let S := freeSectorGaussianScale T ρ
  let m := freeSectorGaussianTiltCenter T ρ t
  let u : Fin 2 → ℝ := ![m.1, m.2]
  have hu : Q *ᵥ u = v := precision_mulVec_tiltCenter T ρ t
  have huv : u ⬝ᵥ v = (v ⬝ᵥ (S *ᵥ v)) / Real.pi := by
    change ![m.1, m.2] ⬝ᵥ v = _
    rw [gaussianTiltCenter_vector T ρ t, smul_dotProduct, dotProduct_comm (S *ᵥ v) v,
      div_eq_mul_inv, mul_comm, smul_eq_mul]
  change freeSectorGaussianSum T ρ t =
    Real.exp ((v ⬝ᵥ (S *ᵥ v)) / (2 * Real.pi)) * freeSectorShiftedGaussianSum T ρ m
  rw [freeSectorShiftedGaussianSum_eq_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro p
  let x : Fin 2 → ℝ := ![(p.1 : ℝ), (p.2 : ℝ)]
  have hx : ![(p.1 : ℝ) - m.1, (p.2 : ℝ) - m.2] = x - u := by
    ext i
    fin_cases i <;> simp [x, u]
  have hxv : x ⬝ᵥ v = t.1 * p.1 + t.2 * p.2 := by
    simp [x, v, dotProduct, Fin.sum_univ_two]
    ring
  change Real.exp (-(x ⬝ᵥ (Q *ᵥ x)) / 2 + t.1 * p.1 + t.2 * p.2) =
    Real.exp ((v ⬝ᵥ (S *ᵥ v)) / (2 * Real.pi)) *
      Real.exp (-(![(p.1 : ℝ) - m.1, (p.2 : ℝ) - m.2] ⬝ᵥ
        (Q *ᵥ ![(p.1 : ℝ) - m.1, (p.2 : ℝ) - m.2])) / 2)
  have hcomm : u ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ v := by
    rw [← hu]
    exact dotProduct_precision_comm T ρ u x
  rw [hx, ← Real.exp_add]
  congr 1
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hu, hcomm]
  have hbulk : (v ⬝ᵥ (S *ᵥ v)) / (2 * Real.pi) = (u ⬝ᵥ v) / 2 := by
    rw [huv]
    ring
  rw [hbulk, hxv]
  ring

end

end TiltedIsing.Impl.RG

end
