-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellRows
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorJetGram
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus

/-! # Spatial row and dilation of the actual jet-site covariance

The positive row bounds apply to the same pullback used by the signed
cumulant and its Gram representation. The derivative powers at the two
ends are kept separate for the scale-rescaling argument.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- Number of spatial derivatives on a coordinate jet. -/
@[expose] def taylorJetDegree (a : TaylorJetOrder) : ℕ := (a.1 : ℕ) + (a.2 : ℕ)

/-- The torus position covariance with a coordinate jet at each end. -/
@[expose] noncomputable def taylorJetPropagator (L : ℝ) (k : ℕ) (z : ℂ) (w : ℤˣ)
    (a b : TaylorJetOrder) (x : ℝ × ℝ) : ℂ :=
  torusProbeKernel c0 L
    (fun q => taylorJetMultiplier a q * taylorJetMultiplier b q * P.shellMultiplier c0 k z w q)
    x

/-- Pullback to the jet-site basis has the exact antiperiodic Fourier row. -/
theorem taylorJetCov_eq_position {L : ℝ} (hL : L ≠ 0) {N : ℕ} (hN : 0 < N) (k : ℕ)
    (z : ℂ) (s t : TaylorJetSite N) :
    siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.shellCovariance c0 L k z) (taylorJetEquiv N s) (taylorJetEquiv N t) =
      if s.1.2 = t.1.2 then P.taylorJetPropagator c0 L k z s.1.2 s.2 t.2
        (samplePoint L N t.1.1 - samplePoint L N s.1.1) else 0 := by
  have hL2 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL)
  simp only [siteCov, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← (irEquiv c0 L).sum_comp, Fintype.sum_prod_type]
  simp only [taylorJetProbe, Equiv.symm_apply_apply, probeBlack, probeWhite, Bool.false_eq_true,
    ite_false, ite_true]
  split_ifs with hω
  · rw [taylorJetPropagator, torusProbeKernel, Finset.mul_sum, ← Finset.sum_coe_sort (irModes c0 L)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single s.1.2]
    · simp only [ite_true, ← hω, shellCovariance, Equiv.symm_apply_apply,
        probeCoeff, Bool.false_eq_true, ite_false]
      rw [← samplePhase_div L hL N hN n.1]
      simp only [shellMultiplier, modeMomentum]
      push_cast
      field_simp
    · intro w _ hw
      simp [hw]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : w = s.1.2
    · simp [hw, hω]
    · simp [hw]

/-- Dilation of the two-endpoint momentum monomial. -/
theorem taylorJetMultiplier_smul (a : TaylorJetOrder) (s : ℝ) (q : ℝ × ℝ) :
    taylorJetMultiplier a (s • q) = (s : ℂ)^taylorJetDegree a * taylorJetMultiplier a q := by
  simp only [taylorJetMultiplier, taylorJetDegree, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Complex.ofReal_mul, mul_pow, pow_add]
  ring

/-- In grid units the derivative covariance is the scale-one weighted
symbol times one inverse scale for the field and one scale per derivative. -/
theorem taylorJetPropagator_eq_scaled (L : ℝ) (k : ℕ) (z : ℂ) (w : ℤˣ)
    (a b : TaylorJetOrder) (x : ℝ × ℝ) :
    P.taylorJetPropagator c0 L k z w a b x =
      (((2 : ℝ)^k * (((2 : ℝ)^k)⁻¹)^(taylorJetDegree a + taylorJetDegree b) : ℝ) : ℂ) *
        torusProbeKernel c0 L (fun q => P.taylorShellSymbol c0 z w a b ((2 : ℝ)^k • q)) x := by
  let d : ℝ := 2^k
  have hd : 0 < d := by dsimp [d]; positivity
  have hq (q : ℝ × ℝ) : q = d⁻¹ • (d • q) := by
    rw [smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
  have hjet (j : TaylorJetOrder) (q : ℝ × ℝ) :
      taylorJetMultiplier j q =
        ((d⁻¹ : ℝ) : ℂ)^taylorJetDegree j * taylorJetMultiplier j (d • q) := by
    conv_lhs => rw [hq q]
    rw [taylorJetMultiplier_smul]
  have hm (q : ℝ × ℝ) :
      taylorJetMultiplier a q * taylorJetMultiplier b q * P.shellMultiplier c0 k z w q =
        ((d * d⁻¹ ^ (taylorJetDegree a + taylorJetDegree b) : ℝ) : ℂ) *
          P.taylorShellSymbol c0 z w a b (d • q) := by
    rw [P.shellMultiplier_scale c0 k z w q, hjet a, hjet b]
    simp only [taylorShellSymbol, Complex.ofReal_mul, Complex.ofReal_pow, pow_add, d]
    ring
  unfold taylorJetPropagator
  simp_rw [hm]
  simp only [torusProbeKernel]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

/-- Weighted rooted row for the physical jet covariance, with the scale
and the two derivative powers explicit. -/
theorem taylorJetPropagator_gridRow (hc : 0 < c0) :
    ∃ D d : ℝ, 0 < D ∧ 0 < d ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w a b (k : ℕ) {L : ℝ}, 0 < L → ∀ {N : ℕ}, 0 < N →
        L ≤ N * (Real.pi / c0) → ∀ (x : ℝ × ℝ) (flip : Bool),
        (L / N)^2 * (∑ j : Fin N × Fin N,
          let y := samplePoint L N j - x
          ‖P.taylorJetPropagator c0 L k z w a b (if flip then -y else y)‖ *
            Real.exp (d / 2 * Real.sqrt (quotientRadius (L / 2^k) (((2 : ℝ)^k)⁻¹ • y)))) ≤
        (2 : ℝ)^k * (((2 : ℝ)^k)⁻¹)^(taylorJetDegree a + taylorJetDegree b) * D := by
  obtain ⟨D, d, hD, hd, hrow⟩ := P.taylorShellSymbol_gridRow c0 hc
  refine ⟨D, d, hD, hd, ?_⟩
  intro z hz w a b k L hL N hN hm x flip
  let f : ℝ := (2 : ℝ)^k * (((2 : ℝ)^k)⁻¹)^(taylorJetDegree a + taylorJetDegree b)
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hterm (u : ℝ × ℝ) :
      ‖P.taylorJetPropagator c0 L k z w a b u‖ =
        f * ‖torusProbeKernel c0 L
          (fun q => P.taylorShellSymbol c0 z w a b ((2 : ℝ)^k • q)) u‖ := by
    rw [P.taylorJetPropagator_eq_scaled, norm_mul, Complex.norm_real, Real.norm_of_nonneg hf]
  simp only [hterm, mul_assoc]
  rw [← Finset.mul_sum, mul_left_comm ((L / N)^2) f]
  simpa only [f, mul_assoc] using
    mul_le_mul_of_nonneg_left (hrow z hz w a b k hL hN hm x flip) hf

end TiltedIsing.Impl.Reference.GMT20Parameters
