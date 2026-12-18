-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorPressureTaylor

import TiltedIsing.Impl.Sector.FreeCentralSectorTiltLiquid

/-! # The centered bulk exponent at the physical logarithmic tilt -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped Matrix

noncomputable section

private theorem freeSectorVolume_le_shape (T : RGTorusShape) (H : ℝ)
    (hT : rgTorusShapeNorm T ≤ H) :
    freeSectorVolume T ≤ 2 * (H * (T.scale : ℝ)) ^ 2 := by
  let n := (T.scale : ℝ)
  let B := T.basis
  have hn : 0 < n := by dsimp [n]; positivity
  let F := rgMatrixFrobenius ((B.a : ℝ) / n) ((B.b : ℝ) / n) ((B.c : ℝ) / n) ((B.d : ℝ) / n)
  have hF : F ≤ H := by
    refine le_trans ?_ hT
    change F ≤ F + rgMatrixFrobenius (n * B.i₁₁) (n * B.i₁₂) (n * B.i₂₁) (n * B.i₂₂)
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  obtain ⟨ha, hb, hc, hd⟩ := abs_le_rgMatrixFrobenius ((B.a : ℝ) / n) ((B.b : ℝ) / n)
    ((B.c : ℝ) / n) ((B.d : ℝ) / n)
  have hentry (x : ℝ) (hx : |x / n| ≤ F) : |x| ≤ H * n := by
    rw [abs_div, abs_of_pos hn] at hx
    exact (div_le_iff₀ hn).mp (hx.trans hF)
  have hnonneg := (abs_nonneg _).trans (hentry B.a ha)
  rw [freeSectorVolume_eq_abs_det]
  change |(B.a : ℝ) * B.d - (B.b : ℝ) * B.c| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul, pow_two]
  exact add_le_add
    (mul_le_mul (hentry _ ha) (hentry _ hd) (abs_nonneg _) hnonneg)
    (mul_le_mul (hentry _ hb) (hentry _ hc) (abs_nonneg _) hnonneg)

private def logWeightIncrement (T : RGTorusShape) (t : ℝ × ℝ) : ℝ × ℝ :=
  (freeSectorLogWeightTilt T t 1, freeSectorLogWeightTilt T t 2)

private theorem bulk_linear_term (T : RGTorusShape) (ρ : OpenDensitySimplex) (t : ℝ × ℝ) :
    let v := logWeightIncrement T t
    freeSectorVolume T * (ρ.1 1 * v.1 + ρ.1 2 * v.2) =
      t.1 * (freeSectorCenter T ρ).1 + t.2 * (freeSectorCenter T ρ).2 := by
  simp [logWeightIncrement, freeSectorLogWeightTilt, freeSectorCenter, torusCutCoordinates]
  ring

private theorem bulk_quadratic_term (T : RGTorusShape) (ρ : OpenDensitySimplex) (t : ℝ × ℝ) :
    let v := logWeightIncrement T t
    let x : Fin 2 → ℝ := ![t.1, t.2]
    let H := freeSectorNodeHessian ρ
    freeSectorVolume T *
      ((H 0 0 * v.1 ^ 2 - 2 * H 0 1 * v.1 * v.2 + H 1 1 * v.2 ^ 2) /
        (2 * (Real.pi * Real.sqrt H.det))) =
      (x ⬝ᵥ (freeSectorGaussianScale T ρ *ᵥ x)) / (2 * Real.pi) := by
  have hsym : freeSectorNodeHessian ρ 1 0 = freeSectorNodeHessian ρ 0 1 := rfl
  simp [logWeightIncrement, freeSectorLogWeightTilt, freeSectorGaussianScale, dotProduct,
    Matrix.mulVec, Matrix.vecMul, Matrix.mul_apply, Fin.sum_univ_two, hsym, div_eq_mul_inv]
  ring

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The compact density set and
shape bound determine the constant and the threshold. The shifted
density is read from the actual tilted coefficients. After subtracting
the target homology, the bulk exponent is the quadratic form of the
Gaussian covariance, with a uniform inverse-scale remainder. -/
theorem freeSectorTiltedPressure_centered_error
    (K : Set OpenDensitySimplex) (hK : IsCompact K) (H : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (T : RGTorusShape),
      N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K,
        ∀ (t : ℝ × ℝ), ‖t‖ ≤ 1 → ∀ ρ' : OpenDensitySimplex,
          freeWeights ρ' = freeSectorTiltedWeights T ρ t →
          let x : Fin 2 → ℝ := ![t.1, t.2]
          |freeSectorVolume T * (freeSectorPressure ρ' - freeSectorPressure ρ) -
            (t.1 * (freeSectorCenter T ρ).1 + t.2 * (freeSectorCenter T ρ).2) -
              (x ⬝ᵥ (freeSectorGaussianScale T ρ *ᵥ x)) / (2 * Real.pi)| ≤ C / (T.scale : ℝ) := by
  obtain ⟨C, δ, hC, hδ, hTaylor⟩ := freeSectorLogWeightPressureTaylorStatement K hK
  let A := max H 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * A / δ)
  refine ⟨16 * C * A ^ 5, by positivity, N₀, fun T hN hT ρ hρ t ht ρ' hw => ?_⟩
  let n := (T.scale : ℝ)
  let v := logWeightIncrement T t
  have hn : 0 < n := by dsimp [n]; positivity
  have hVA := freeSectorVolume_le_shape T A (hT.trans (le_max_left _ _))
  have hV : 0 ≤ freeSectorVolume T := by rw [freeSectorVolume_eq_abs_det]; positivity
  have hv : ‖v‖ ≤ 2 * (A / n) := by
    rw [Prod.norm_def, max_le_iff]
    constructor
    · exact (freeSectorLogWeightTilt_abs_le T A (hT.trans (le_max_left _ _)) t 1).trans
        (mul_le_of_le_one_right (by positivity) ht)
    · exact (freeSectorLogWeightTilt_abs_le T A (hT.trans (le_max_left _ _)) t 2).trans
        (mul_le_of_le_one_right (by positivity) ht)
  have hn₀ : (N₀ : ℝ) ≤ n := by
    change (N₀ : ℝ) ≤ ((T.scale : ℕ) : ℝ)
    exact_mod_cast hN
  have hvδ : ‖v‖ ≤ δ := hv.trans (by
    have hh := (div_lt_iff₀ hδ).mp (hN₀.trans_le hn₀)
    rw [← mul_div_assoc, div_le_iff₀ hn]
    linarith)
  have hp : freeSectorLogWeightPressure (freeSectorLogWeights ρ + v) = freeSectorPressure ρ' := by
    apply freeSectorLogWeightPressure_eq
    · change Real.exp (Real.log (freeWeights ρ 1) + freeSectorLogWeightTilt T t 1) =
        freeWeights ρ' 1
      rw [Real.exp_add, Real.exp_log (Transfer.freeWeights_positive ρ 1), hw]
      rfl
    · change Real.exp (Real.log (freeWeights ρ 2) + freeSectorLogWeightTilt T t 2) =
        freeWeights ρ' 2
      rw [Real.exp_add, Real.exp_log (Transfer.freeWeights_positive ρ 2), hw]
      rfl
  have hQ := hTaylor ρ hρ v hvδ
  rw [hp] at hQ
  let x : Fin 2 → ℝ := ![t.1, t.2]
  change |freeSectorVolume T * (freeSectorPressure ρ' - freeSectorPressure ρ) -
      (t.1 * (freeSectorCenter T ρ).1 + t.2 * (freeSectorCenter T ρ).2) -
        (x ⬝ᵥ (freeSectorGaussianScale T ρ *ᵥ x)) / (2 * Real.pi)| ≤ _
  rw [← bulk_linear_term, ← bulk_quadratic_term]
  have hEq :
      freeSectorVolume T * (freeSectorPressure ρ' - freeSectorPressure ρ) -
        freeSectorVolume T * (ρ.1 1 * v.1 + ρ.1 2 * v.2) -
        freeSectorVolume T *
          ((freeSectorNodeHessian ρ 0 0 * v.1 ^ 2 -
            2 * freeSectorNodeHessian ρ 0 1 * v.1 * v.2 +
              freeSectorNodeHessian ρ 1 1 * v.2 ^ 2) /
            (2 * (Real.pi * Real.sqrt (freeSectorNodeHessian ρ).det))) =
      freeSectorVolume T * (freeSectorPressure ρ' - freeSectorPressureQuadratic ρ v) := by
    unfold freeSectorPressureQuadratic
    ring
  rw [hEq, abs_mul, abs_of_nonneg hV]
  calc
    _ ≤ freeSectorVolume T * (C * ‖v‖ ^ 3) := mul_le_mul_of_nonneg_left hQ hV
    _ ≤ 2 * (A * n) ^ 2 * (C * (2 * (A / n)) ^ 3) := by gcongr
    _ = 16 * C * A ^ 5 / n := by
      field_simp [hn.ne']
      ring

end

end TiltedIsing.Impl.RG

end
