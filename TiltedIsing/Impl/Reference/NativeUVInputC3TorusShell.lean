-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PlanarShell
public import TiltedIsing.Impl.RG.ReferenceUVPoissonScale
import Mathlib.Tactic

/-! # The finite C.3 shell as an antiperiodic image sum -/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators ContDiff FourierTransform SchwartzMap Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem c3Shell_unit_zero_above (chirality : Bool) (q : ℝ × ℝ)
    (hq : 2 ≤ momentumNorm q) : nativeUVC3ShellPropagator 0 chirality q = 0 := by
  have hh : 2 ≤ 2 * momentumNorm q := by linarith
  norm_num [nativeUVC3ShellPropagator, GMT17Native.chartProfile.eq_zero _ hq,
    GMT17Native.chartProfile.eq_zero _ hh]

private theorem c3HalfPeriodCharacter (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourier n (fun _ => ((1 / 2 : ℝ) : UnitAddCircle)) =
      referenceDensityTorusImageSign (n 0, n 1) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_add]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ) * (↑(1 / 2 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ) * (↑(1 / 2 : ℝ) : ℂ) =
      ((n 0 + n 1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite,
    referenceDensityTorusImageSign]

private theorem c3Shell_profileSchwartz (L : ℝ) (hL : 0 < L) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) :
    ∃ (f : 𝓢(ReferenceSamplingPlane, ℂ)) (R : ℝ),
      (∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
        nativeUVC3ShellPropagator h chirality ((2 * Real.pi / L) • (q 0, q 1)) *
          Complex.exp (-Complex.I * (momentumPairing ((2 * Real.pi / L) • (q 0, q 1)) x : ℝ))) ∧
      (∀ q : Fin 2 → ℝ, (∃ i, R < |q i|) → f (WithLp.toLp 2 q) = 0) := by
  let r : ℝ := 2 * Real.pi / L
  let s : ℝ := (2 : ℝ) ^ (-h)
  let R : ℝ := 2 / (s * r)
  have hr : 0 < r := div_pos (by positivity) hL
  have hs : 0 < s := by dsimp [s]; positivity
  let P : ReferenceSamplingPlane →L[ℝ] (ℝ × ℝ) :=
    ((ContinuousLinearMap.proj (R := ℝ) 0).prod (ContinuousLinearMap.proj (R := ℝ) 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
  let f₀ : ReferenceSamplingPlane → ℂ := fun q =>
    nativeUVC3ShellPropagator h chirality (r • P q) *
      Complex.exp (-Complex.I * (momentumPairing (r • P q) x : ℝ))
  have h₀ : ContDiff ℝ ∞ f₀ := by
    unfold f₀
    apply ContDiff.mul
    · simp_rw [nativeUVC3ShellPropagator_rescale h chirality]
      exact contDiff_const.mul ((nativeUVC3ShellPropagator_zero_contDiff chirality).comp
        (by fun_prop))
    · simp_rw [← momentumPairingCLM_apply]
      have hswap (q : ReferenceSamplingPlane) :
          (momentumPairingCLM (r • P q)) x = momentumPairingCLM x (r • P q) := by
        simp [momentumPairingCLM_apply, momentumPairing, mul_comm]
      have hcast : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane =>
          ((momentumPairingCLM (r • P q)) x : ℂ)) := by
        simp_rw [hswap]
        have hmap : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane => r • P q) := by
          fun_prop
        have hp : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane =>
            momentumPairingCLM x (r • P q)) := (momentumPairingCLM x).contDiff.comp hmap
        change ContDiff ℝ ∞ (Complex.ofRealCLM ∘
          fun q : ReferenceSamplingPlane => momentumPairingCLM x (r • P q))
        exact Complex.ofRealCLM.contDiff.comp hp
      exact Complex.contDiff_exp.comp (contDiff_const.mul hcast)
  have hzero (q : Fin 2 → ℝ) (hq : ∃ i, R < |q i|) : f₀ (WithLp.toLp 2 q) = 0 := by
    have hP : P (WithLp.toLp 2 q) = (q 0, q 1) := rfl
    have hcoord : ∀ i : Fin 2, |q i| ≤ momentumNorm (q 0, q 1) := by
      intro i
      rw [← Real.sqrt_sq_eq_abs (q i)]
      apply Real.sqrt_le_sqrt
      fin_cases i
      · change (q 0)^2 ≤ (q 0)^2 + (q 1)^2
        nlinarith
      · change (q 1)^2 ≤ (q 0)^2 + (q 1)^2
        nlinarith
    obtain ⟨i, hi⟩ := hq
    have hnorm : 2 ≤ momentumNorm ((s * r) • (q 0, q 1)) := by
      change 2 ≤ momentumNorm ((s * r) * q 0, (s * r) * q 1)
      rw [momentumNorm_scale (q 0, q 1) _ (mul_pos hs hr)]
      exact ((div_le_iff₀ (mul_pos hs hr)).mp (hi.le.trans (hcoord i))).trans_eq
        (mul_comm _ _)
    unfold f₀
    rw [nativeUVC3ShellPropagator_rescale h chirality, hP]
    change (s : ℂ) * nativeUVC3ShellPropagator 0 chirality (s • r • (q 0, q 1)) *
      Complex.exp _ = _
    rw [smul_smul, c3Shell_unit_zero_above _ _ hnorm]
    simp
  have hc : HasCompactSupport f₀ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) :
        IsCompact ((WithLp.toLp 2) '' Set.Icc (fun _ : Fin 2 => -R) (fun _ => R)))
    intro q hq
    refine ⟨q.ofLp, ?_, rfl⟩
    constructor <;> intro i
    · by_contra h
      have hlt : q.ofLp i < -R := lt_of_not_ge h
      exact hq (hzero _ ⟨i, (by linarith : R < -q.ofLp i).trans_le (neg_le_abs _)⟩)
    · by_contra h
      exact hq (hzero _ ⟨i, (lt_of_not_ge h).trans_le (le_abs_self _)⟩)
  exact ⟨hc.toSchwartzMap h₀, R, fun _ => rfl, hzero⟩

private theorem c3Shell_zero_off_retained (L : ℝ) (N : ℕ) (h : ℤ) (hh : h ≤ N)
    (chirality : Bool) (k : ℤ × ℤ) (hk : k ∉ referenceDensityRetainedModeSet L N) :
    nativeUVC3ShellPropagator h chirality (referenceDensityShellMomentum L k) = 0 := by
  by_contra hne
  have ha : nativeUVC3ShellCutoff L h k ≠ 0 := by
    intro hz
    exact hne (by
      change (nativeUVC3ShellCutoff L h k : ℂ) / _ = 0
      rw [hz, Complex.ofReal_zero, zero_div])
  let p := referenceDensityShellMomentum L k
  let s : ℝ := (2 : ℝ)^N
  have hs : 0 < s := by dsimp [s]; positivity
  have hr : momentumNorm p < 2*s :=
    (nativeUVC3ShellCutoff_support L h k ha).2.trans_le (by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [s, zpow_natCast] using
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hh)
  have hnorm : momentumNorm (s⁻¹ • p) < 2 := by
    change momentumNorm (s⁻¹ * p.1, s⁻¹ * p.2) < 2
    rw [momentumNorm_scale p _ (inv_pos.mpr hs), inv_mul_lt_iff₀ hs]
    simpa only [mul_comm s 2] using hr
  have hsq : momentumNorm (s⁻¹ • p)^2 =
      (s⁻¹ • p).1^2 + (s⁻¹ • p).2^2 := Real.sq_sqrt (by positivity)
  apply hk
  change honeycombShellCutoff (s⁻¹ • p) ≠ 0
  simp only [honeycombShellCutoff, ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le]
  nlinarith [momentumNorm_nonneg (s⁻¹ • p)]

private theorem c3FiniteShell_eq_sum (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) :
    nativeUVC3FiniteShellKernel L hL M h chirality x =
      ((L : ℂ)^2)⁻¹ * ∑ k : ReferenceDensityRetainedMode L hL M,
        Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) *
          nativeUVC3ShellPropagator h chirality (referenceDensityShellMomentum L k.1) := by
  unfold nativeUVC3FiniteShellKernel nativeUVC3ShellActive
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : nativeUVC3ShellCutoff L h k.1 ≠ 0
  · simp [hk, mul_comm]
  · have hz : (nativeUVC3ShellCutoff L h k.1 : ℂ) = 0 := by
      rw [not_ne_iff.mp hk, Complex.ofReal_zero]
    have hm : nativeUVC3ShellPropagator h chirality (referenceDensityShellMomentum L k.1) = 0 := by
      change (nativeUVC3ShellCutoff L h k.1 : ℂ) / _ = 0
      rw [hz, zero_div]
    simp [hk, hm]

/-- The finite Fourier covariance is exactly the *reflected* antiperiodic
image periodization of the planar shell in the repository's phase
convention. This is the Poisson identification needed before using
the image tail estimate on the physical shell. -/
theorem nativeUVC3FiniteShell_eq_reflected_image (L : ℝ) (hL : 0 < L) (N : ℕ)
    (h : ℤ) (hh : h ≤ N) (chirality : Bool) (x : ℝ × ℝ) :
    nativeUVC3FiniteShellKernel L hL N h chirality x =
      ∑' k : ℤ × ℤ, referenceDensityTorusImageSign k *
        shellInverseFourierInterpolation (nativeUVC3ShellPropagator h chirality)
          (-(x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))) := by
  obtain ⟨f, R, hf, hz⟩ := c3Shell_profileSchwartz L hL h chirality x
  have hP := referenceUV_shifted_poisson f R hz (fun _ => (1 / 2 : ℝ))
  simp_rw [referenceUV_sampled_fourier_apply _ L hL x f hf, c3HalfPeriodCharacter] at hP
  let e := finTwoArrowEquiv ℤ
  have hRHS := e.tsum_eq (fun k : ℤ × ℤ =>
    (L : ℂ)^2 * shellInverseFourierInterpolation (nativeUVC3ShellPropagator h chirality)
      (-(x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))) * referenceDensityTorusImageSign k)
  change _ = (∑' k : ℤ × ℤ, referenceDensityTorusImageSign k *
    shellInverseFourierInterpolation (nativeUVC3ShellPropagator h chirality)
      (-(x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))))
  have hS (k : ℤ × ℤ) :
      f (WithLp.toLp 2 ((fun _ => (1 / 2 : ℝ)) + ![(k.1 : ℝ), (k.2 : ℝ)])) =
        Complex.exp (referenceDensityTorusRawFourierPhase L k x) *
          nativeUVC3ShellPropagator h chirality (referenceDensityShellMomentum L k) := by
    rw [hf, mul_comm, referenceDensityTorusRawFourierPhase]
    have hq :
        ((2 * Real.pi / L) •
          (((fun _ : Fin 2 => (1 / 2 : ℝ)) + ![(k.1 : ℝ), (k.2 : ℝ)]) 0,
           ((fun _ : Fin 2 => (1 / 2 : ℝ)) + ![(k.1 : ℝ), (k.2 : ℝ)]) 1) : ℝ × ℝ) =
        referenceDensityShellMomentum L k := by
      change (2 * Real.pi / L) • ((1 / 2 : ℝ) + k.1, (1 / 2 : ℝ) + k.2) =
        (2 * Real.pi / L) • ((k.1 : ℝ) + 1 / 2, (k.2 : ℝ) + 1 / 2)
      rw [add_comm (1 / 2 : ℝ) (k.1 : ℝ), add_comm (1 / 2 : ℝ) (k.2 : ℝ)]
    rw [hq]
    rfl
  simp_rw [hS] at hP

  -- The finite support carrier contains every nonzero summand.
  classical
  let F := fun k : ℤ × ℤ => Complex.exp (referenceDensityTorusRawFourierPhase L k x) *
    nativeUVC3ShellPropagator h chirality (referenceDensityShellMomentum L k)
  have hsupport : ∀ k ∉ referenceDensityRetainedModeSet L N, F k = 0 := by
    intro k hk
    simp [F, c3Shell_zero_off_retained L N h hh chirality k hk]
  have ht : (∑' k : ℤ × ℤ, F k) =
      ∑ k : ReferenceDensityRetainedMode L hL N, F k.1 := by
    calc
      _ = ∑' k : ReferenceDensityRetainedMode L hL N, F k.1 := by
        exact (tsum_subtype_eq_of_support_subset (fun k hk => by
          by_contra hnk; exact hk (hsupport k hnk))).symm
      _ = _ := tsum_fintype _
  have hP' : (∑' k : ℤ × ℤ, F k) =
      (L : ℂ)^2 * ∑' k : ℤ × ℤ, referenceDensityTorusImageSign k *
        shellInverseFourierInterpolation (nativeUVC3ShellPropagator h chirality)
          (-(x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))) := by
    rw [← tsum_mul_left]
    exact hP.trans (hRHS.trans (tsum_congr fun k => by ring))
  rw [c3FiniteShell_eq_sum]
  change ((L : ℂ)^2)⁻¹ * (∑ k : ReferenceDensityRetainedMode L hL N, F k.1) = _
  rw [← ht, hP', ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')

end TiltedIsing.Impl.Reference
