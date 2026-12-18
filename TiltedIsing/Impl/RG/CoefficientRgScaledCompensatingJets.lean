-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceLocalGevrey
public import TiltedIsing.Impl.RG.InfraredCovarianceRescaledJets
import TiltedIsing.Impl.RG.ReferenceLatticeGMT20Bridge
import Mathlib.Tactic

/-! # Compensating jets in units of the outer cutoff -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

/-- The affine correction divided by the squared outer scale has bounded
coefficients when the chart parameter is in the moving ball. In the
rescaled coordinates the cutoff has a fixed profile, so the derivative
constants precede the physical outer scale (§5.4.3 [`sec:physical-matching`]). -/
theorem coefficientRgCompensatingJet_scaledGevrey
    {ι : Type*} (χ : (ℝ × ℝ) → ℝ) (hχ : IsGevreyTwo χ)
    (hχsupport : ∀ q, 2 < momentumNorm q → χ q = 0)
    (A : ι → (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    {M I : ℝ} (hM : 0 < M) (hI : 0 < I)
    (hmap : ∀ i, ‖(A i).toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(A i).symm.toContinuousLinearMap‖ ≤ I)
    (v : ι → PhysicalChartParameter) (hcoeff : ∀ i, physicalChartParameterNorm (v i) ≤ 1) :
    UniformGevreyTwoFamily ι ℂ (fun i q => (χ (A i q) : ℂ) *
      ((v i).1 + (v i).2.1 * (q.1 : ℂ) + (v i).2.2 * (q.2 : ℂ))) := by
  let χC : (ℝ × ℝ) → ℂ := fun q => (χ q : ℂ)
  obtain ⟨C, B, hC, hB, hsm, hjets⟩ :=
    uniformGevreyTwo_comp_linearMap χC (isGevreyTwo_ofReal hχ)
      (fun i => (A i).toContinuousLinearMap) M hM.le hmap
  let R := 4 * I
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let J (i : ι) : (ℝ × ℝ) →L[ℝ] ℂ :=
    (v i).2.1 • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    (v i).2.2 • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hJ (i : ι) (q : ℝ × ℝ) :
      J i q = (v i).2.1 * (q.1 : ℂ) + (v i).2.2 * (q.2 : ℂ) := by
    simp [J, smul_eq_mul]
  refine ⟨2 * C * max (2 * (1 + R)) 2, 4 * max B 1, by positivity, by positivity, ?_, ?_⟩
  · intro i
    have heq : (fun q => χC (A i q) * ((v i).1 + J i q)) =
        (fun q => χC (A i q) *
          ((v i).1 + (v i).2.1 * (q.1 : ℂ) + (v i).2.2 * (q.2 : ℂ))) := by
      funext q
      rw [hJ, add_assoc]
    change ContDiff ℝ ∞ (fun q => χC (A i q) *
      ((v i).1 + (v i).2.1 * (q.1 : ℂ) + (v i).2.2 * (q.2 : ℂ)))
    rw [← heq]
    exact (hsm i).mul (contDiff_const.add (J i).contDiff)
  · intro i n q
    let g : (ℝ × ℝ) → ℂ := fun x => (v i).1 + J i x
    have hgs : ContDiff ℝ ∞ g := contDiff_const.add (J i).contDiff
    obtain ⟨h₀, h₁, h₂⟩ : ‖(v i).1‖ ≤ 1 ∧ ‖(v i).2.1‖ ≤ 1 ∧ ‖(v i).2.2‖ ≤ 1 := by
      have h := hcoeff i
      unfold physicalChartParameterNorm at h
      have hsq := Real.sq_sqrt (show 0 ≤ ‖(v i).1‖ ^ 2 + ‖(v i).2.1‖ ^ 2 +
        ‖(v i).2.2‖ ^ 2 by positivity)
      have hsq' := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      rw [hsq] at hsq'
      exact ⟨by nlinarith [sq_nonneg ‖(v i).2.1‖, sq_nonneg ‖(v i).2.2‖],
        by nlinarith [sq_nonneg ‖(v i).1‖, sq_nonneg ‖(v i).2.2‖],
        by nlinarith [sq_nonneg ‖(v i).1‖, sq_nonneg ‖(v i).2.1‖]⟩
    have hJpoint (x : ℝ × ℝ) : ‖J i x‖ ≤ 2 * ‖x‖ := by
      rw [hJ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
      linarith [mul_le_mul h₁ (norm_fst_le x) (norm_nonneg x.1) (by norm_num),
        mul_le_mul h₂ (norm_snd_le x) (norm_nonneg x.2) (by norm_num)]
    have hderiv (x : ℝ × ℝ) : fderiv ℝ g x = J i :=
      (((J i).hasFDerivAt (x := x)).const_add (v i).1).fderiv
    have hzero (x : ℝ × ℝ) (hx : R < momentumNorm x) : χC (A i x) = 0 := by
      have hbound : ‖x‖ ≤ I * ‖A i x‖ := by
        have h := (A i).symm.toContinuousLinearMap.le_opNorm (A i x)
        simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h
        exact h.trans (mul_le_mul_of_nonneg_right (hinv i) (norm_nonneg _))
      have hxnorm := momentumNorm_le_sqrt_two_mul_productNorm x
      have hsqrt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
      have hmom : momentumNorm x ≤ 2 * (I * momentumNorm (A i x)) :=
        hxnorm.trans (mul_le_mul hsqrt (hbound.trans
          (mul_le_mul_of_nonneg_left (momentumProductNorm_le _) hI.le)) (norm_nonneg _) (by norm_num))
      have hx' : 2 < momentumNorm (A i x) := by
        by_contra! hn
        dsimp [R] at hx
        nlinarith [mul_le_mul_of_nonneg_left hn hI.le]
      simp [χC, hχsupport _ hx']
    have hprod := isGevreyTwo_mul_of_supported_affine_explicit (hsm i) C B hC hB (hjets i)
      hgs 2 R (by norm_num) hR
      (fun x => (norm_add_le _ _).trans (by
        have h := (hJpoint x).trans
          (mul_le_mul_of_nonneg_left (momentumProductNorm_le x) (by norm_num))
        linarith))
      (fun x => by rw [norm_iteratedFDeriv_one, hderiv]; exact (J i).opNorm_le_bound (by norm_num) hJpoint)
      (fun k hk x => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
        rw [iteratedFDeriv_succ_eq_comp_right, funext hderiv]
        simp [iteratedFDeriv_const_of_ne (show k ≠ 0 by omega)])
      hzero
    have heq : (fun x => χC ((A i).toContinuousLinearMap x) * g x) = (fun x : ℝ × ℝ => (χ (A i x) : ℂ) *
        ((v i).1 + (v i).2.1 * (x.1 : ℂ) + (v i).2.2 * (x.2 : ℂ))) := by
      funext x
      dsimp [g, χC]
      rw [hJ, add_assoc]
    rw [heq] at hprod
    exact hprod.2 n q

end TiltedIsing.Impl.RG
