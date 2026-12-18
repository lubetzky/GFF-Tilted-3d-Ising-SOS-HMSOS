-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVPoissonScale
public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusImageTail
import Mathlib.Tactic

/-! # The physical shell is the antiperiodic image series -/

public section
open scoped BigOperators SchwartzMap FourierTransform ContDiff
namespace TiltedIsing.Impl.RG

private theorem referenceUV_half_period_character (n : Fin 2 → ℤ) :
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

private theorem referenceUV_shell_profileSchwartz (L : ℝ) (hL : 0 < L) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) :
    ∃ (f : 𝓢(ReferenceSamplingPlane, ℂ)) (R : ℝ),
      (∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
        referenceDensityShellProfilePropagator h chirality ((2 * Real.pi / L) • (q 0, q 1)) *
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
    referenceDensityShellProfilePropagator h chirality (r • P q) *
      Complex.exp (-Complex.I * (momentumPairing (r • P q) x : ℝ))
  have h₀ : ContDiff ℝ ∞ f₀ := by
    unfold f₀
    apply ContDiff.mul
    · simp_rw [referenceDensityShellProfilePropagator_rescale h chirality]
      exact contDiff_const.mul ((referenceDensityShellProfilePropagator_zero_contDiff chirality).comp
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
    rw [referenceDensityShellProfilePropagator_rescale h chirality, hP, ← Complex.ofReal_zpow]
    change (s : ℂ) * referenceDensityShellProfilePropagator 0 chirality (s • r • (q 0, q 1)) *
      Complex.exp _ = _
    rw [smul_smul, referenceDensityShellProfilePropagator,
      referenceDensityShellProfileCutoff_zero_above _ hnorm]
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

/-- Every active shell mode at or below the upper cutoff belongs
to the finite retained carrier. -/
private theorem referenceUV_shell_zero_off_retained (L : ℝ) (N : ℕ) (h : ℤ)
    (hh : h ≤ N) (chirality : Bool) (k : ℤ × ℤ)
    (hk : k ∉ referenceDensityRetainedModeSet L N) :
    referenceDensityShellPropagator L h chirality k = 0 := by
  have hz : referenceDensityScaleCutoff L N k = 0 := by
    have hk' : referenceDensityCutoffMultiplier L N k = 0 := by
      by_contra hc
      exact hk hc
    simpa [referenceDensityScaleCutoff, referenceDensityShellMomentum,
      referenceDensityCutoffMultiplier, referenceDensityPhysicalCutoffScale,
      referenceDensityUVScale, zpow_neg, zpow_natCast] using hk'
  have hmono : referenceDensityScaleCutoff L h k ≤ referenceDensityScaleCutoff L N k := by
    unfold referenceDensityScaleCutoff
    apply honeycombShellCutoff_antitone
    let q := referenceDensityShellMomentum L k
    change momentumNorm ((2 : ℝ)^(-(N : ℤ)) * q.1, (2 : ℝ)^(-(N : ℤ)) * q.2) ≤
      momentumNorm ((2 : ℝ)^(-h) * q.1, (2 : ℝ)^(-h) * q.2)
    rw [momentumNorm_scale q _ (by positivity), momentumNorm_scale q _ (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hh)) (momentumNorm_nonneg q)
  have hnonneg (j : ℤ) : 0 ≤ referenceDensityScaleCutoff L j k :=
    (honeycombShellCutoff_mem_unitInterval _).1
  have hz' : referenceDensityScaleCutoff L h k = 0 :=
    le_antisymm (hmono.trans_eq hz) (hnonneg h)
  have hsh := referenceDensityShellCutoff_nonneg L h k
  rw [referenceDensityShellCutoff, hz'] at hsh
  have hz'' : referenceDensityScaleCutoff L (h - 1) k = 0 := by
    linarith [hnonneg (h - 1)]
  simp [referenceDensityShellPropagator, referenceDensityShellCutoff, hz', hz'']

/-- The finite Fourier covariance is exactly the *reflected* antiperiodic
image periodization of the planar shell in the repository's phase
convention. This is the Poisson identification needed before using
the image tail estimate on the physical shell. -/
theorem referenceTorus_finiteShell_eq_reflected_image (L : ℝ) (hL : 0 < L) (N : ℕ)
    (h : ℤ) (hh : h ≤ N) (chirality : Bool) (x : ℝ × ℝ) :
    referenceDensityFiniteTorusShellKernel L hL N h chirality x =
      ∑' k : ℤ × ℤ, referenceDensityTorusImageSign k *
        shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h chirality)
          (-(x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))) := by
  obtain ⟨f, R, hf, hz⟩ := referenceUV_shell_profileSchwartz L hL h chirality x
  have hP := referenceUV_shifted_poisson f R hz (fun _ => (1 / 2 : ℝ))
  simp_rw [referenceUV_sampled_fourier_apply _ L hL x f hf, referenceUV_half_period_character] at hP
  let e := finTwoArrowEquiv ℤ
  have hRHS := e.tsum_eq (fun k : ℤ × ℤ =>
    (L : ℂ)^2 * shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h chirality)
      (-(x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))) * referenceDensityTorusImageSign k)
  change _ = (∑' k : ℤ × ℤ, referenceDensityTorusImageSign k *
    shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h chirality)
      (-(x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))))
  have hS (k : ℤ × ℤ) :
      f (WithLp.toLp 2 ((fun _ => (1 / 2 : ℝ)) + ![(k.1 : ℝ), (k.2 : ℝ)])) =
        Complex.exp (referenceDensityTorusRawFourierPhase L k x) *
          referenceDensityShellPropagator L h chirality k := by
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
    referenceDensityShellPropagator L h chirality k
  have hsupport : ∀ k ∉ referenceDensityRetainedModeSet L N, F k = 0 := by
    intro k hk
    simp [F, referenceUV_shell_zero_off_retained L N h hh chirality k hk]
  have ht : (∑' k : ℤ × ℤ, F k) =
      ∑ k : ReferenceDensityRetainedMode L hL N, F k.1 := by
    calc
      _ = ∑' k : ReferenceDensityRetainedMode L hL N, F k.1 := by
        exact (tsum_subtype_eq_of_support_subset (fun k hk => by
          by_contra hnk; exact hk (hsupport k hnk))).symm
      _ = _ := tsum_fintype _
  have hP' : (∑' k : ℤ × ℤ, F k) =
      (L : ℂ)^2 * ∑' k : ℤ × ℤ, referenceDensityTorusImageSign k *
        shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h chirality)
          (-(x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))) := by
    rw [← tsum_mul_left]
    exact hP.trans (hRHS.trans (tsum_congr fun k => by ring))
  unfold referenceDensityFiniteTorusShellKernel
  change ((L : ℂ)^2)⁻¹ * (∑ k : ReferenceDensityRetainedMode L hL N, F k.1) = _
  rw [← ht, hP', ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')

/-- The finite shell equals the reflected image series in the
common negative Fourier phase. -/
theorem referenceTorus_finiteShell_eq_image (L : ℝ) (hL : 0 < L) (N : ℕ)
    (h : ℤ) (hh : h ≤ N) (chirality : Bool) (x : ℝ × ℝ) :
    referenceDensityFiniteTorusShellKernel L hL N h chirality x =
      referenceDensityTorusShellImageKernel L hL h chirality x := by
  rw [referenceTorus_finiteShell_eq_reflected_image L hL N h hh chirality,
    referenceDensityTorusShellImageKernel]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := Neg.neg, invFun := Neg.neg, left_inv := neg_neg, right_inv := neg_neg }
  rw [← e.tsum_eq]
  apply tsum_congr
  intro k
  have hv : (L * ((e k).1 : ℝ), L * ((e k).2 : ℝ)) =
      -(L * (k.1 : ℝ), L * (k.2 : ℝ)) := by
    ext <;> simp [e, mul_neg]
  have hs : referenceDensityTorusImageSign (e k) = referenceDensityTorusImageSign k := by
    unfold referenceDensityTorusImageSign
    change (if Even (-k.1 + -k.2) then (1 : ℂ) else -1) =
      (if Even (k.1 + k.2) then (1 : ℂ) else -1)
    rw [← neg_add]
    simp only [even_neg]
  rw [hv, hs, neg_add, neg_neg]

/-- The actual finite Fourier shell satisfies the close-lift
comparison, uniformly in every upper cutoff containing the shell. -/
theorem referenceTorus_finiteShell_sub_planar_bound (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ)
      (chirality : Bool) (x : ℝ × ℝ), h ≤ N → cstar ≤ L * (2 : ℝ) ^ h → ‖x‖ ≤ L / 4 →
      ‖referenceDensityFiniteTorusShellKernel L hL N h chirality x -
        shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h chirality) (-x)‖ ≤
          C * (2 : ℝ) ^ h * Real.exp (-c * Real.sqrt ((2 : ℝ) ^ h * L)) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := referenceTorus_shell_image_sub_planar_bound cstar hcstar
  refine ⟨C, c, hC, hc, ?_⟩
  intro L hL N h chirality x hh hstop hx
  rw [referenceTorus_finiteShell_eq_image L hL N h hh chirality x]
  exact hbound L hL h chirality x hstop hx

end TiltedIsing.Impl.RG
