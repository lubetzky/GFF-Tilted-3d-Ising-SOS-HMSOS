-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellCovariance
public import TiltedIsing.Impl.Reference.GMT17PureLocalJetScaling

/-! # Dimensionless BBF covariance of the jet sites

The two generator factors convert the physical jet shell into the
covariance of the scaled interaction. In the spatial row the inverse
scale is now the inverse rescaled cell area. The Gram constant is
independent of scale and volume.
-/

public section

open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The field and derivative factors of one jet generator. -/
@[expose] noncomputable def taylorJetFieldScale (k : ℕ) (a : TaylorJetOrder) : ℝ :=
  Real.sqrt (((2 : ℝ)^k)⁻¹) * (((2 : ℝ)^k)⁻¹)^taylorJetDegree a

theorem taylorJetFieldScale_pos (k : ℕ) (a : TaylorJetOrder) :
    0 < taylorJetFieldScale k a := by
  unfold taylorJetFieldScale
  positivity

private theorem taylorJetFieldScale_mul (k : ℕ) (a b : TaylorJetOrder) :
    taylorJetFieldScale k a * taylorJetFieldScale k b =
      (((2 : ℝ)^k)⁻¹) * (((2 : ℝ)^k)⁻¹)^(taylorJetDegree a + taylorJetDegree b) := by
  unfold taylorJetFieldScale
  rw [pow_add]
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]

/-- Scale-independent Gram vectors for the derivative labels. -/
@[expose] noncomputable def normalizedTaylorJetGram (L : ℝ) (N k : ℕ) (z : ℂ)
    (plus : Bool) (p : Fin (taylorJetDim N)) : CorrectGramSpace :=
  let s := (taylorJetEquiv N).symm p
  (((taylorJetFieldScale k s.2)⁻¹ : ℝ) : ℂ) • P.taylorJetGram c0 L N k z plus s

/-- Covariance pulled back through the physical probes and rescaled by
the inverse of both generator factors. -/
@[expose] noncomputable def normalizedTaylorJetCov (L : ℝ) (N k : ℕ) (z : ℂ) :
    Matrix (Fin (taylorJetDim N)) (Fin (taylorJetDim N)) ℂ :=
  Matrix.of fun p q =>
    ((taylorJetFieldScale k ((taylorJetEquiv N).symm p).2)⁻¹ : ℝ) *
      siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L k z) p q *
      ((taylorJetFieldScale k ((taylorJetEquiv N).symm q).2)⁻¹ : ℝ)

theorem normalizedTaylorJetCov_eq_inner {L : ℝ} (hL : L ≠ 0) (N k : ℕ) (z : ℂ)
    (p q : Fin (taylorJetDim N)) :
    P.normalizedTaylorJetCov c0 L N k z p q =
      ⟪P.normalizedTaylorJetGram c0 L N k z false p,
        P.normalizedTaylorJetGram c0 L N k z true q⟫_ℂ := by
  let a := (taylorJetEquiv N).symm p
  let b := (taylorJetEquiv N).symm q
  have h := P.taylorJetCov_eq_inner c0 hL N k z a b
  simp only [a, b, Equiv.apply_symm_apply] at h
  rw [normalizedTaylorJetCov, Matrix.of_apply, h, normalizedTaylorJetGram,
    normalizedTaylorJetGram]
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

/-- A single Gram bound works for every derivative label and scale. -/
theorem norm_normalizedTaylorJetGram_le (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    (N k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (plus : Bool) (p : Fin (taylorJetDim N)) :
    ‖P.normalizedTaylorJetGram c0 L N k z plus p‖ ≤
      Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4 := by
  let a := (taylorJetEquiv N).symm p
  let s := (((2 : ℝ)^k)⁻¹)
  let m := taylorJetDegree a.2
  let A := 192 * c0 / (Real.pi^2 * P.sqrtDisc)
  have hA : 0 < A := div_pos (by positivity) (mul_pos (by positivity) P.sqrtDisc_pos)
  have hs : 0 < s := by dsimp [s]; positivity
  have hf := taylorJetFieldScale_pos k a.2
  have hfac : (taylorJetFieldScale k a.2)^2 = s * (s^m)^2 := by
    rw [taylorJetFieldScale, mul_pow, Real.sq_sqrt hs.le]
  have h := P.norm_taylorJetGram_sq_le c0 hc hL N k hz plus a
  change ‖P.taylorJetGram c0 L N k z plus a‖ ^ 2 ≤ ((c0 / 2^k)^m)^2 * (A / 2^k) at h
  rw [div_eq_mul_inv, div_eq_mul_inv, show ((2 : ℝ)^k)⁻¹ = s from rfl, mul_pow, mul_pow] at h
  have hm : m ≤ 4 := by
    have h₁ := a.2.1.isLt
    have h₂ := a.2.2.isLt
    dsimp [m, taylorJetDegree]
    omega
  have hpow : c0^m ≤ (max 1 c0)^4 :=
    (pow_le_pow_left₀ hc.le (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hm)
  have hdim : ‖P.taylorJetGram c0 L N k z plus a‖ ≤
      taylorJetFieldScale k a.2 * (Real.sqrt A * (max 1 c0)^4) := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hA.le, hfac]
    calc
      _ ≤ (c0^m * s^m)^2 * (A * s) := by
        simpa only [mul_pow] using h
      _ = s * (s^m)^2 * (A * (c0^m)^2) := by ring
      _ ≤ _ := by gcongr
  change ‖(((taylorJetFieldScale k a.2)⁻¹ : ℝ) : ℂ) • P.taylorJetGram c0 L N k z plus a‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hf.le)]
  exact (mul_le_mul_of_nonneg_left hdim (inv_nonneg.mpr hf.le)).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul])

/-- Exact normalized spatial covariance, including the restriction to
equal chiralities and the scale-one area factor. -/
theorem normalizedTaylorJetCov_eq_position {L : ℝ} (hL : L ≠ 0) {N : ℕ}
    (hN : 0 < N) (k : ℕ) (z : ℂ) (a b : TaylorJetSite N) :
    P.normalizedTaylorJetCov c0 L N k z (taylorJetEquiv N a) (taylorJetEquiv N b) =
      if a.1.2 = b.1.2 then
        ((((2 : ℝ)^k)^2 : ℝ) : ℂ) * torusProbeKernel c0 L
          (fun q => P.taylorShellSymbol c0 z a.1.2 a.2 b.2 ((2 : ℝ)^k • q))
          (samplePoint L N b.1.1 - samplePoint L N a.1.1) else 0 := by
  rw [normalizedTaylorJetCov, Matrix.of_apply, P.taylorJetCov_eq_position c0 hL hN k z]
  simp only [Equiv.symm_apply_apply]
  split_ifs
  · rw [P.taylorJetPropagator_eq_scaled]
    have hscale :
        (taylorJetFieldScale k a.2)⁻¹ *
          ((2 : ℝ)^k * (((2 : ℝ)^k)⁻¹)^(taylorJetDegree a.2 + taylorJetDegree b.2)) *
          (taylorJetFieldScale k b.2)⁻¹ = ((2 : ℝ)^k)^2 := by
      have ha := (taylorJetFieldScale_pos k a.2).ne'
      have hb := (taylorJetFieldScale_pos k b.2).ne'
      have h := taylorJetFieldScale_mul k a.2 b.2
      have hs : (2 : ℝ)^k ≠ 0 := by positivity
      field_simp [ha, hb]
      rw [show taylorJetFieldScale k a.2 * (2 : ℝ)^k * taylorJetFieldScale k b.2 =
        (2 : ℝ)^k * (taylorJetFieldScale k a.2 * taylorJetFieldScale k b.2) by ring, h,
        ← mul_assoc, mul_inv_cancel₀ hs, one_mul, one_div]
    have hs : (((taylorJetFieldScale k a.2)⁻¹ : ℝ) : ℂ) *
        (((2 : ℝ)^k * (((2 : ℝ)^k)⁻¹)^(taylorJetDegree a.2 + taylorJetDegree b.2) : ℝ) : ℂ) *
        (((taylorJetFieldScale k b.2)⁻¹ : ℝ) : ℂ) = ((((2 : ℝ)^k)^2 : ℝ) : ℂ) := by
      exact_mod_cast hscale
    linear_combination
      torusProbeKernel c0 L (fun q => P.taylorShellSymbol c0 z a.1.2 a.2 b.2 ((2 : ℝ)^k • q))
        (samplePoint L N b.1.1 - samplePoint L N a.1.1) * hs
  · simp

end TiltedIsing.Impl.Reference.GMT20Parameters
