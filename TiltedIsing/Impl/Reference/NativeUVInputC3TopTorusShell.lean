-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPlanarShell
public import TiltedIsing.Impl.RG.ReferenceUVPoissonScale
import Mathlib.Tactic

/-! # Periodization of the transported Appendix C.3 upper shell -/

public section

open Filter MeasureTheory
open scoped BigOperators ContDiff FourierTransform SchwartzMap Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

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

private theorem sampledSymbolSchwartz (L : ℝ) (hL : 0 < L)
    (m : (ℝ × ℝ) → ℂ) (hm : ContDiff ℝ ∞ m) (R₀ : ℝ) (_hR : 0 < R₀)
    (hzero : ∀ q, R₀ ≤ momentumNorm q → m q = 0) (x : ℝ × ℝ) :
    ∃ (f : 𝓢(ReferenceSamplingPlane, ℂ)) (R : ℝ),
      (∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
        m ((2 * Real.pi / L) • (q 0, q 1)) *
          Complex.exp (-Complex.I * (momentumPairing ((2 * Real.pi / L) • (q 0, q 1)) x : ℝ))) ∧
      (∀ q : Fin 2 → ℝ, (∃ i, R < |q i|) → f (WithLp.toLp 2 q) = 0) := by
  let r : ℝ := 2 * Real.pi / L
  let R := R₀ / r
  have hr : 0 < r := div_pos (by positivity) hL
  let P : ReferenceSamplingPlane →L[ℝ] (ℝ × ℝ) :=
    ((ContinuousLinearMap.proj (R := ℝ) 0).prod (ContinuousLinearMap.proj (R := ℝ) 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
  let f₀ : ReferenceSamplingPlane → ℂ := fun q =>
    m (r • P q) * Complex.exp (-Complex.I * (momentumPairing (r • P q) x : ℝ))
  have h₀ : ContDiff ℝ ∞ f₀ := by
    unfold f₀
    apply ContDiff.mul
    · exact hm.comp (by fun_prop)
    · have hswap (q : ReferenceSamplingPlane) :
          momentumPairingCLM (r • P q) x = momentumPairingCLM x (r • P q) := by
        simp [momentumPairingCLM_apply, momentumPairing, mul_comm]
      have hcast : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane =>
          ((momentumPairingCLM (r • P q)) x : ℂ)) := by
        simp_rw [hswap]
        have hmap : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane => r • P q) := by fun_prop
        exact Complex.ofRealCLM.contDiff.comp ((momentumPairingCLM x).contDiff.comp hmap)
      simp_rw [← momentumPairingCLM_apply]
      exact Complex.contDiff_exp.comp (contDiff_const.mul hcast)
  have hzero' (q : Fin 2 → ℝ) (hq : ∃ i, R < |q i|) : f₀ (WithLp.toLp 2 q) = 0 := by
    have hP : P (WithLp.toLp 2 q) = (q 0, q 1) := rfl
    obtain ⟨i, hi⟩ := hq
    have hcoord : |q i| ≤ momentumNorm (q 0, q 1) := by
      rw [← Real.sqrt_sq_eq_abs (q i)]
      apply Real.sqrt_le_sqrt
      fin_cases i
      · change (q 0)^2 ≤ (q 0)^2 + (q 1)^2
        nlinarith
      · change (q 1)^2 ≤ (q 0)^2 + (q 1)^2
        nlinarith
    have hnorm : R₀ ≤ momentumNorm (r • (q 0, q 1)) := by
      have he : momentumNorm (r • (q 0, q 1)) = r * momentumNorm (q 0, q 1) :=
        momentumNorm_scale _ _ hr
      rw [he, mul_comm r]
      exact (div_le_iff₀ hr).mp (hi.le.trans hcoord)
    unfold f₀
    rw [hP, hzero _ hnorm, zero_mul]
  have hc : HasCompactSupport f₀ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) :
        IsCompact ((WithLp.toLp 2) '' Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R)))
    intro q hq
    refine ⟨q.ofLp, ?_, rfl⟩
    constructor <;> intro i
    · by_contra h
      have hlt : q.ofLp i < -R := lt_of_not_ge h
      exact hq (hzero' _ ⟨i, (by linarith : R < -q.ofLp i).trans_le (neg_le_abs _)⟩)
    · by_contra h
      have hlt : R < q.ofLp i := lt_of_not_ge h
      exact hq (hzero' _ ⟨i, hlt.trans_le (le_abs_self _)⟩)
  exact ⟨hc.toSchwartzMap h₀, R, fun _ => rfl, hzero'⟩

/-- A smooth compactly supported chiral multiplier on the shifted momentum
grid has the signed antiperiodic image sum in the repository's phase
convention. -/
theorem nativeUV_antiperiodic_symbol_periodize (L : ℝ) (hL : 0 < L)
    (m : (ℝ × ℝ) → ℂ) (hm : ContDiff ℝ ∞ m) (R : ℝ) (hR : 0 < R)
    (hzero : ∀ q, R ≤ momentumNorm q → m q = 0) (x : ℝ × ℝ) :
    ((L : ℂ)^2)⁻¹ * (∑' k : ℤ × ℤ, m (referenceDensityShellMomentum L k) *
      Complex.exp (referenceDensityTorusRawFourierPhase L k x)) =
      ∑' k : ℤ × ℤ, referenceDensityTorusImageSign k *
        shellInverseFourierInterpolation m (-(x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))) := by
  obtain ⟨f, B, hf, hz⟩ := sampledSymbolSchwartz L hL m hm R hR hzero x
  have hP := referenceUV_shifted_poisson f B hz (fun _ => (1 / 2 : ℝ))
  simp_rw [referenceUV_sampled_fourier_apply _ L hL x f hf, c3HalfPeriodCharacter] at hP
  let e := finTwoArrowEquiv ℤ
  have hRHS := e.tsum_eq (fun k : ℤ × ℤ =>
    (L : ℂ)^2 * shellInverseFourierInterpolation m
      (-(x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))) * referenceDensityTorusImageSign k)
  have hS (k : ℤ × ℤ) :
      f (WithLp.toLp 2 ((fun _ => (1 / 2 : ℝ)) + ![(k.1 : ℝ), (k.2 : ℝ)])) =
        m (referenceDensityShellMomentum L k) *
          Complex.exp (referenceDensityTorusRawFourierPhase L k x) := by
    rw [hf, referenceDensityTorusRawFourierPhase]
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
  have hP' : (∑' k : ℤ × ℤ, m (referenceDensityShellMomentum L k) *
      Complex.exp (referenceDensityTorusRawFourierPhase L k x)) =
      (L : ℂ)^2 * ∑' k : ℤ × ℤ, referenceDensityTorusImageSign k *
        shellInverseFourierInterpolation m (-(x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))) := by
    rw [← tsum_mul_left]
    exact hP.trans (hRHS.trans (tsum_congr fun k => by ring))
  rw [hP']
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')), one_mul]

/-- The finite top-shell covariance is the spatial periodization of the
exact real-dilated upper shell. -/
theorem nativeUVC3TopShell_eq_reflected_image (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (M : ℕ) (chirality : Bool) (x : ℝ × ℝ) :
    nativeUVC3TopShellKernel L hL t M chirality x =
      ∑' k : ℤ × ℤ, referenceDensityTorusImageSign k *
        shellInverseFourierInterpolation (nativeUVC3TopShellPropagator t M chirality)
          (-(x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))) := by
  classical
  let F := fun k : ℤ × ℤ => nativeUVC3TopShellMultiplier L t M chirality k *
    Complex.exp (referenceDensityTorusRawFourierPhase L k x)
  have hzero (n : ℤ × ℤ) (hn : n ∉ referenceDensityRetainedModeSet L (M+1)) : F n = 0 := by
    have hr := le_of_not_gt ((nativeUVC3_mem_retainedModeSet_iff L (M+1) n).not.mp hn)
    rw [pow_succ, show 2 * ((2 : ℝ)^M * 2) = 4 * (2 : ℝ)^M by ring] at hr
    simp [F, nativeUVC3TopShellMultiplier, nativeUVC3TopShellPropagator_zero_above t M chirality _ hr]
  have hF : (∑ k : ReferenceDensityRetainedMode L hL (M+1), F k.1) = ∑' k, F k := by
    calc
      _ = ∑' k : ReferenceDensityRetainedMode L hL (M+1), F k.1 := (tsum_fintype _).symm
      _ = _ := tsum_subtype_eq_of_support_subset (fun k hk => by
        by_contra hn
        exact hk (hzero k hn))
  unfold nativeUVC3TopShellKernel nativeUVC3TopShellActive
  rw [Finset.sum_filter]
  have hterm (k : ReferenceDensityRetainedMode L hL (M+1)) :
      (if nativeUVC3TopCutoff L t M k.1 ≠ nativeUVC3ScaleCutoff L M k.1 then F k.1 else 0) =
        F k.1 := by
    split_ifs with hk
    · rfl
    · rw [not_ne_iff] at hk
      change 0 = nativeUVC3TopShellMultiplier L t M chirality k.1 * _
      have hm : nativeUVC3TopShellMultiplier L t M chirality k.1 = 0 := by
        change ((nativeUVC3TopCutoff L t M k.1 - nativeUVC3ScaleCutoff L M k.1 : ℝ) : ℂ) / _ = 0
        rw [hk, sub_self, Complex.ofReal_zero, zero_div]
      rw [hm, zero_mul]
  simp_rw [show ∀ k : ReferenceDensityRetainedMode L hL (M+1),
    nativeUVC3TopShellMultiplier L t M chirality k.1 *
      Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) = F k.1 from fun _ => rfl,
    hterm]
  rw [hF]
  exact nativeUV_antiperiodic_symbol_periodize L hL _ (nativeUVC3TopShellPropagator_contDiff t M chirality)
    (4*(2 : ℝ)^M) (by positivity) (nativeUVC3TopShellPropagator_zero_above t M chirality) x

end TiltedIsing.Impl.Reference
