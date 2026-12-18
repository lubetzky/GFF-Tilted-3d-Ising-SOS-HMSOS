-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeSites
public import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus

/-!
# Position-space derivative covariance

For the enlarged site algebra, the covariance is the single-scale torus
propagator with the black momentum multiplier inserted. The same antiperiodic
Poisson identity applies, since multiplication by a coordinate preserves
smoothness and support. This is the tree-line kernel for the derivative labels
in GMT20 §6.4.1 (arXiv:1904.07526).
-/

@[expose] public section

open scoped BigOperators ContDiff

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- One of the three multipliers of a black derivative-site label. -/
noncomputable def derivativeMomentum (a : Fin 3) (q : ℝ × ℝ) : ℂ :=
  if a = 0 then 1 else if a = 1 then q.1 else q.2

/-- The torus shell with one black-label multiplier. -/
noncomputable def derivativePropagator (L : ℝ) (k : ℕ) (z : ℂ) (w : ℤˣ) (a : Fin 3)
    (x : ℝ × ℝ) : ℂ :=
  (((L ^ 2)⁻¹ : ℝ) : ℂ) * ∑ n ∈ irModes c0 L,
    (derivativeMomentum a (adaptedMode L n) * P.shellMultiplier c0 k z w (adaptedMode L n)) *
      Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ))

/-- The pulled-back position covariance is diagonal in chirality, with one black multiplier. -/
theorem derivativeSiteCov_eq_position {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (k : ℕ)
    (z : ℂ) (s t : DerivativeSite N) :
    siteCov (derivativeBlack c0 L N) (derivativeWhite c0 L N) (P.shellCovariance c0 L k z)
        (derivativeEquiv N s) (derivativeEquiv N t) =
      if s.1.2 = t.1.2 then P.derivativePropagator c0 L k z s.1.2 s.2
        (samplePoint L N t.1.1 - samplePoint L N s.1.1) else 0 := by
  have hL2 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL)
  simp only [siteCov, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← (irEquiv c0 L).sum_comp, Fintype.sum_prod_type]
  simp only [derivativeBlack, derivativeWhite, Equiv.symm_apply_apply, probeBlack, probeWhite]
  split_ifs with hω
  · rw [derivativePropagator, Finset.mul_sum, ← Finset.sum_coe_sort (irModes c0 L)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single s.1.2]
    · simp only [ite_true, ← hω, shellCovariance, Equiv.symm_apply_apply, probeCoeff,
        Bool.false_eq_true, ite_false]
      rw [← samplePhase_div L hL N hN n.1]
      simp only [derivativeMomentum, derivativeWeight, shellMultiplier, modeMomentum]
      push_cast
      field_simp
    · intro w _ hw
      simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : w = s.1.2
    · simp [hw, hω]
    · simp [hw]

/-- A black-coordinate multiplier preserves the antiperiodic image identity of the shell. -/
theorem derivativePropagator_eq_image (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) (w : ℤˣ) (a : Fin 3) (x : ℝ × ℝ) :
    P.derivativePropagator c0 L k z w a x =
      ∑' j : ℤ × ℤ, imageSign j *
        shellInverseFourierInterpolation
          (fun q => derivativeMomentum a q * P.shellMultiplier c0 k z w q)
          (x - (L * (j.1 : ℝ), L * (j.2 : ℝ))) := by
  have hm : ContDiff ℝ ∞ (derivativeMomentum a) := by
    unfold derivativeMomentum
    split_ifs
    · exact contDiff_const
    · exact Complex.ofRealCLM.contDiff.comp contDiff_fst
    · exact Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact irModeSum_eq_image hc _ (hm.mul (P.contDiff_shellMultiplier c0 hc k hz w))
    (fun q hq => by rw [P.shellMultiplier_eq_zero_of_le c0 hc k z w hq, mul_zero]) hL x

/-- The position covariance of a derivative site gains an extra inverse scale under exact
dilation, because the Fourier multiplier has degree one. -/
theorem derivativePropagator_scale (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ) (z : ℂ) (w : ℤˣ)
    (a : Fin 3) (x : ℝ × ℝ) :
    P.derivativePropagator c0 L k z w a x =
      (((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * (if a = 0 then 1 else (((2 : ℝ) ^ k)⁻¹ : ℝ))) *
        P.derivativePropagator c0 (L / 2 ^ k) 0 z w a (((2 : ℝ) ^ k)⁻¹ • x) := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hℓ : 0 < L / 2 ^ k := by positivity
  unfold derivativePropagator
  let f (n : ℤ × ℤ) :=
    (derivativeMomentum a (adaptedMode (L / 2 ^ k) n) *
      P.shellMultiplier c0 0 z w (adaptedMode (L / 2 ^ k) n)) *
      Complex.exp (Complex.I * (momentumPairing (adaptedMode (L / 2 ^ k) n)
        (((2 : ℝ) ^ k)⁻¹ • x) : ℂ))
  let d : ℝ := if a = 0 then 1 else ((2 : ℝ) ^ k)⁻¹
  have hterm (n : ℤ × ℤ) :
      (derivativeMomentum a (adaptedMode L n) * P.shellMultiplier c0 k z w (adaptedMode L n)) *
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ)) =
      (((2 : ℝ) ^ k : ℝ) : ℂ) * (d : ℂ) * f n := by
    rw [P.shellMultiplier_scale c0 k z w, ← adaptedMode_div_two_pow]
    have hp : momentumPairing (adaptedMode (L / 2 ^ k) n) (((2 : ℝ) ^ k)⁻¹ • x) =
        momentumPairing (adaptedMode L n) x := by
      rw [adaptedMode_div_two_pow]
      simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
    simp only [f, hp]
    have hd : derivativeMomentum a (adaptedMode L n) =
        (d : ℂ) * derivativeMomentum a (adaptedMode (L / 2 ^ k) n) := by
      rw [adaptedMode_div_two_pow]
      simp only [derivativeMomentum, d, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      split_ifs <;> push_cast <;> field_simp
    rw [hd]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hsum : ∑ n ∈ irModes c0 L, f n = ∑ n ∈ irModes c0 (L / 2 ^ k), f n := by
    refine (Finset.sum_subset (irModes_div_two_pow_subset c0 hc hL k) fun n _ hn => ?_).symm
    simp only [f]
    rw [P.shellMultiplier_eq_zero_of_le c0 hc 0 z w (le_planeNorm_of_not_mem_irModes hc hℓ hn),
      mul_zero, zero_mul]
  rw [hsum]
  change _ = (((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * (d : ℂ)) * _
  push_cast
  field_simp
  simp only [f, one_div]

end TiltedIsing.Impl.Reference.GMT20Parameters
