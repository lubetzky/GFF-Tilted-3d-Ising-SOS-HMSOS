-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVGaussianPhysical

/-! # Centered Gaussian shell-pair bound -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The normalized dual Gaussian second moment. -/
@[expose] noncomputable def referenceLatticeGaussianSecondMoment
    (B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  |B.det|⁻¹ * (∑' p : ℤ × ℤ,
    momentumNorm (referenceLatticePeriodicMomentum B p) ^ 2 *
      Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 4))

/-- The second moment is nonnegative. -/
theorem referenceLatticeGaussianSecondMoment_nonneg
    (B : Matrix (Fin 2) (Fin 2) ℝ) :
    0 ≤ referenceLatticeGaussianSecondMoment B := by
  unfold referenceLatticeGaussianSecondMoment
  positivity

/-- The centered Gaussian weight is controlled by the normalized dual second moment. -/
theorem referenceLatticeCenteredGaussianWeight_le_secondMoment
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (x : ℝ × ℝ) :
    referenceLatticeCenteredGaussianWeight B x ≤
      ENNReal.ofReal (referenceLatticeGaussianSecondMoment B) * ENNReal.ofReal ‖x‖ ^ 2 := by
  have hn := momentumNorm_le_sqrt_two_mul_productNorm x
  have hs : momentumNorm x ^ 2 / 2 ≤ ‖x‖ ^ 2 := by
    have hr : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hp : 0 ≤ momentumNorm x := momentumNorm_nonneg x
    nlinarith [sq_nonneg (Real.sqrt 2 * ‖x‖ - momentumNorm x),
      mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x)]
  have hb := referenceLatticeCenteredGaussian_bound B hB x
  change |referenceLatticePeriodizedGaussian B x - referenceLatticePeriodizedGaussian B 0| ≤
    referenceLatticeGaussianSecondMoment B * (momentumNorm x ^ 2 / 2) at hb
  unfold referenceLatticeCenteredGaussianWeight
  calc
    _ ≤ ENNReal.ofReal (referenceLatticeGaussianSecondMoment B * ‖x‖ ^ 2) :=
      ENNReal.ofReal_le_ofReal (hb.trans (mul_le_mul_of_nonneg_left hs
        (referenceLatticeGaussianSecondMoment_nonneg B)))
    _ = _ := by
      rw [ENNReal.ofReal_mul (referenceLatticeGaussianSecondMoment_nonneg B), ENNReal.ofReal_pow (norm_nonneg x)]

/-- Integer momentum labels are bounded uniformly by dual momenta on a
compact family of invertible period matrices. -/
theorem referenceLattice_compact_periodicMomentum_label_bound
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ p : ℤ × ℤ,
      momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) ≤
        C * momentumNorm (referenceLatticePeriodicMomentum B p) := by
  have hc : Continuous (fun B : Matrix (Fin 2) (Fin 2) ℝ => B.transpose) := by
    fun_prop
  obtain ⟨E, hE, hupper⟩ := referenceLattice_compact_uniform_upper_bound
    ((fun B : Matrix (Fin 2) (Fin 2) ℝ => B.transpose) '' K) (hK.image hc)
  refine ⟨(2 * Real.pi)⁻¹ * E, by positivity, ?_⟩
  intro B hBK p
  have hbound := hupper B.transpose ⟨B, hBK, rfl⟩ (referenceLatticePeriodicMomentum B p)
  have hcoord : ((p.1 : ℝ), (p.2 : ℝ)) = (2 * Real.pi)⁻¹ •
      referenceLatticeMatrixApply B.transpose (referenceLatticePeriodicMomentum B p) := by
    rw [referenceLatticePeriodicMomentum, referenceLatticeMatrixApply_smul,
      referenceLatticeMatrixApply_mul, referenceLattice_transpose_mul_inv_transpose B (hdet B hBK),
      referenceLatticeMatrixApply_one, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  rw [hcoord]
  change momentumNorm ((2 * Real.pi)⁻¹ * (referenceLatticeMatrixApply B.transpose
    (referenceLatticePeriodicMomentum B p)).1, (2 * Real.pi)⁻¹ *
    (referenceLatticeMatrixApply B.transpose (referenceLatticePeriodicMomentum B p)).2) ≤ _
  rw [momentumNorm_scale _ _ (inv_pos.mpr (by positivity))]
  nlinarith [mul_le_mul_of_nonneg_left hbound (show 0 ≤ (2 * Real.pi)⁻¹ by positivity)]

/-- A Gaussian second moment admits a stretched-exponential majorant. -/
theorem referenceLatticeGaussianSecondMoment_scalar_bound (q : ℝ) (hq : 0 ≤ q) :
    q ^ 2 * Real.exp (-q ^ 2 / 4) ≤ 8 * Real.exp 2 * Real.exp (-Real.sqrt q) := by
  have hsq : Real.sqrt q ≤ 2 + q ^ 2 / 8 := by
    by_cases h : q ≤ 4
    · have hr := Real.sqrt_le_sqrt h
      have h4 : Real.sqrt 4 = 2 := by norm_num
      rw [h4] at hr
      nlinarith [sq_nonneg q]
    · have hr : Real.sqrt q ≤ q := by
        have hq1 : 1 ≤ q := by linarith
        nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg q]
      nlinarith [sq_nonneg (q - 4)]
  have he : q ^ 2 ≤ 8 * Real.exp (q ^ 2 / 8) := by
    have hh := Real.add_one_le_exp (q ^ 2 / 8)
    nlinarith
  calc
    _ ≤ (8 * Real.exp (q ^ 2 / 8)) * Real.exp (-q ^ 2 / 4) := by gcongr
    _ = 8 * Real.exp (-q ^ 2 / 8) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2 <;> ring
    _ ≤ 8 * Real.exp (2 - Real.sqrt q) := by
      gcongr
      linarith
    _ = _ := by
      rw [show 2 - Real.sqrt q = 2 + -Real.sqrt q by ring, Real.exp_add]
      ring

/-- The centered Gaussian shell-pair estimate with its explicit lattice-dependent
second moment. The remaining uniformity question is isolated in that factor. -/
theorem referenceLatticeTorusShellPair_centeredGaussian_bound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, B.det ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ∈ K, ∀ t : ℝ, 0 < t →
      ∀ hB : (t • B).det ≠ 0, ∀ N : ℕ, ∀ h j : ℤ, j ≤ N → ∀ ω ν : Bool,
      (∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
        referenceLatticeCenteredGaussianWeight (t • B) x *
          ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν
            (QuotientAddGroup.mk x)‖ₑ) ≤
        ENNReal.ofReal (referenceLatticeGaussianSecondMoment (t • B)) *
          ENNReal.ofReal (C * (2 : ℝ)^j * (2 : ℝ)^(-3*h)) := by
  obtain ⟨C, hC, h⟩ := referenceLatticeTorusShellPair_centeredGaussian_bound_of_quadratic χ K hK hdet
  refine ⟨C, hC, ?_⟩
  intro B hBK t ht hB N a j hj ω ν
  exact h B hBK t ht hB N a j hj ω ν _ ENNReal.ofReal_ne_top
    (referenceLatticeCenteredGaussianWeight_le_secondMoment (t • B) hB)

end TiltedIsing.Impl.RG
