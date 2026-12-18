-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalShellSmooth
public import TiltedIsing.Impl.RG.ReferenceUVPoissonScale
import Mathlib.Tactic

/-!
# The finite-torus single-scale propagator is the antiperiodic image series

Step (E1) of the tree-line decay (e) of the cluster bound (sub-step (3) of the construction lemma
), shared with the image-propagator comparison (sub-step (4)): by Poisson summation,
the finite-torus propagator `L^{-2} Σ_{n} m(p_n) e^{i p_n·x}` over the antiperiodic modes
`p_n = (2π/L)(n + (1/2,1/2))` of a smooth multiplier `m` supported in `|q| < c₀` is the
antiperiodic image series `Σ_k (-1)^{k₁+k₂} Ĝ_m(x - Lk)` of the planar propagator
`Ĝ_m = RG.shellInverseFourierInterpolation m`. This is the finite-size representation used in
GMT20 App. B (arXiv:1902.09920) and, in the project, in
`RG.referenceTorus_finiteShell_eq_reflected_image` (whose phase convention is the opposite one);
the Poisson formula itself is `RG.referenceUV_shifted_poisson`.

## Statement

* `irModeSum_eq_image` (PROVEN): for `c₀ > 0`, `L > 0`, a `C^∞` multiplier `m: ℝ² → ℂ` with
 `m q = 0` whenever `c₀ ≤ |q|`, and every `x ∈ ℝ²`,
 `L^{-2} Σ_{n ∈ irModes c₀ L} m(p_n) e^{i p_n·x} = Σ'_{k ∈ ℤ²} imageSign k · Ĝ_m(x - Lk)`.
 No premise beyond smoothness and support; the identity is exact for every `L > 0`.
* `positionPropagator_eq_image` (PROVEN): the case `m = shellMultiplier c0 j z w`, under the
 smoothness of that multiplier (which holds at `j = 0`, `z = 0`: `positionPropagator_zero_eq_image`).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators SchwartzMap FourierTransform ContDiff

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The antiperiodic image sign `(-1)^{k₁+k₂}`. -/
noncomputable def imageSign (k : ℤ × ℤ) : ℂ := if Even (k.1 + k.2) then 1 else -1

theorem norm_imageSign (k : ℤ × ℤ) : ‖imageSign k‖ = 1 := by
  unfold imageSign; split_ifs <;> simp

/-- The half-period character is the antiperiodic image sign. -/
theorem halfPeriod_mFourier (n : Fin 2 → ℤ) :
    UnitAddTorus.mFourier n (fun _ => ((1 / 2 : ℝ) : UnitAddCircle)) = imageSign (n 0, n 1) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_add]
  have he : 2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ) * (↑(1 / 2 : ℝ) : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (n 1 : ℂ) * (↑(1 / 2 : ℝ) : ℂ) =
      ((n 0 + n 1 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite, imageSign]

namespace GMT20Parameters

/-- The sampled multiplier as a Schwartz function on the reference plane. -/
theorem exists_schwartz_sampledMultiplier {c0 : ℝ} (m : ℝ × ℝ → ℂ)
    (hm : ContDiff ℝ ∞ m) (hz : ∀ q, c0 ≤ planeNorm q → m q = 0) {L : ℝ} (hL : 0 < L)
    (x : ℝ × ℝ) :
    ∃ (f : 𝓢(ReferenceSamplingPlane, ℂ)) (R : ℝ),
      (∀ q : Fin 2 → ℝ, f (WithLp.toLp 2 q) =
        m ((2 * Real.pi / L) • (q 0, q 1)) *
          Complex.exp (-Complex.I * (momentumPairing ((2 * Real.pi / L) • (q 0, q 1)) x : ℝ))) ∧
      (∀ q : Fin 2 → ℝ, (∃ i, R < |q i|) → f (WithLp.toLp 2 q) = 0) := by
  let r : ℝ := 2 * Real.pi / L
  have hr : 0 < r := div_pos (by positivity) hL
  let R : ℝ := c0 / r
  let Pr : ReferenceSamplingPlane →L[ℝ] (ℝ × ℝ) :=
    ((ContinuousLinearMap.proj (R := ℝ) 0).prod (ContinuousLinearMap.proj (R := ℝ) 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
  let f₀ : ReferenceSamplingPlane → ℂ := fun q =>
    m (r • Pr q) * Complex.exp (-Complex.I * (momentumPairing (r • Pr q) x : ℝ))
  have h₀ : ContDiff ℝ ∞ f₀ := by
    unfold f₀
    apply ContDiff.mul
    · exact hm.comp (by fun_prop)
    · simp_rw [← momentumPairingCLM_apply]
      have hswap (q : ReferenceSamplingPlane) :
          (momentumPairingCLM (r • Pr q)) x = momentumPairingCLM x (r • Pr q) := by
        simp [momentumPairingCLM_apply, momentumPairing, mul_comm]
      have hcast : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane =>
          ((momentumPairingCLM (r • Pr q)) x : ℂ)) := by
        simp_rw [hswap]
        have hmap : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane => r • Pr q) := by
          fun_prop
        have hp : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane =>
            momentumPairingCLM x (r • Pr q)) := (momentumPairingCLM x).contDiff.comp hmap
        change ContDiff ℝ ∞ (Complex.ofRealCLM ∘
          fun q : ReferenceSamplingPlane => momentumPairingCLM x (r • Pr q))
        exact Complex.ofRealCLM.contDiff.comp hp
      exact Complex.contDiff_exp.comp (contDiff_const.mul hcast)
  have hzero (q : Fin 2 → ℝ) (hq : ∃ i, R < |q i|) : f₀ (WithLp.toLp 2 q) = 0 := by
    have hP : Pr (WithLp.toLp 2 q) = (q 0, q 1) := rfl
    obtain ⟨i, hi⟩ := hq
    have hRi : c0 < r * |q i| := by
      have := (div_lt_iff₀ hr).mp hi
      linarith
    have hnorm : c0 ≤ planeNorm (r • (q 0, q 1)) := by
      fin_cases i
      · have h1 := abs_fst_le_planeNorm (r • (q 0, q 1))
        simp only [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_pos hr] at h1
        exact le_trans hRi.le h1
      · have h1 := abs_snd_le_planeNorm (r • (q 0, q 1))
        simp only [Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hr] at h1
        exact le_trans hRi.le h1
    unfold f₀
    rw [hP, hz _ hnorm, zero_mul]
  have hcs : HasCompactSupport f₀ := by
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
  exact ⟨hcs.toSchwartzMap h₀, R, fun _ => rfl, hzero⟩

/-- Every antiperiodic mode outside `irModes c₀ L` has `|p_n| ≥ c₀`. -/
theorem le_planeNorm_of_not_mem_irModes {c0 L : ℝ} (hc : 0 < c0) (hL : 0 < L) {n : ℤ × ℤ}
    (hn : n ∉ irModes c0 L) : c0 ≤ planeNorm (adaptedMode L n) := by
  classical
  by_contra hlt
  push Not at hlt
  apply hn
  unfold irModes
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨?_, hlt⟩
  set R := irBoxRadius c0 L
  have hR : c0 * L / (2 * Real.pi) + 1 ≤ (R : ℝ) := by
    have := Int.le_ceil (c0 * L / (2 * Real.pi))
    simp only [R, irBoxRadius]; push_cast; linarith
  have hr : 0 < 2 * Real.pi / L := div_pos (by positivity) hL
  -- `|n_i + 1/2| < c₀ L/(2π)` in each coordinate.
  have hcoord : ∀ a : ℤ, |2 * Real.pi / L * ((a : ℝ) + 1 / 2)| < c0 → -R ≤ a ∧ a ≤ R := by
    intro a ha
    rw [abs_mul, abs_of_pos hr, ← lt_div_iff₀' hr] at ha
    have hdiv : c0 / (2 * Real.pi / L) = c0 * L / (2 * Real.pi) := by field_simp
    rw [hdiv] at ha
    have h1 := (abs_lt.mp ha).1
    have h2 := (abs_lt.mp ha).2
    constructor
    · have : (-(R : ℝ)) < (a : ℝ) + 1 := by linarith
      have : -R < a + 1 := by exact_mod_cast this
      omega
    · have : (a : ℝ) < R := by linarith
      exact_mod_cast this.le
  have h1 := hcoord n.1 (lt_of_le_of_lt (abs_fst_le_planeNorm (adaptedMode L n)) hlt)
  have h2 := hcoord n.2 (lt_of_le_of_lt (abs_snd_le_planeNorm (adaptedMode L n)) hlt)
  exact ⟨⟨h1.1, h1.2⟩, h2.1, h2.2⟩

/-- **The image identity** (PROVEN): the finite-torus mode sum of a smooth multiplier supported
in `|q| < c₀` is the antiperiodic image series of its planar inverse Fourier transform. -/
theorem irModeSum_eq_image {c0 : ℝ} (hc : 0 < c0) (m : ℝ × ℝ → ℂ) (hm : ContDiff ℝ ∞ m)
    (hz : ∀ q, c0 ≤ planeNorm q → m q = 0) {L : ℝ} (hL : 0 < L) (x : ℝ × ℝ) :
    (((L ^ 2)⁻¹ : ℝ) : ℂ) * ∑ n ∈ irModes c0 L, m (adaptedMode L n) *
        Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ)) =
      ∑' k : ℤ × ℤ, imageSign k *
        shellInverseFourierInterpolation m (x - (L * (k.1 : ℝ), L * (k.2 : ℝ))) := by
  classical
  obtain ⟨f, R, hf, hfz⟩ := exists_schwartz_sampledMultiplier m hm hz hL (-x)
  have hP := referenceUV_shifted_poisson f R hfz (fun _ => (1 / 2 : ℝ))
  simp_rw [referenceUV_sampled_fourier_apply m L hL (-x) f hf, halfPeriod_mFourier] at hP
  let F : ℤ × ℤ → ℂ := fun n => m (adaptedMode L n) *
    Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) x : ℂ))
  have hS (k : ℤ × ℤ) :
      f (WithLp.toLp 2 ((fun _ => (1 / 2 : ℝ)) + ![(k.1 : ℝ), (k.2 : ℝ)])) = F k := by
    rw [hf]
    have hq : ((2 * Real.pi / L) •
          (((fun _ : Fin 2 => (1 / 2 : ℝ)) + ![(k.1 : ℝ), (k.2 : ℝ)]) 0,
           ((fun _ : Fin 2 => (1 / 2 : ℝ)) + ![(k.1 : ℝ), (k.2 : ℝ)]) 1) : ℝ × ℝ) =
        adaptedMode L k := by
      change ((2 * Real.pi / L) * ((1 / 2 : ℝ) + k.1), (2 * Real.pi / L) * ((1 / 2 : ℝ) + k.2)) =
        (2 * Real.pi / L * ((k.1 : ℝ) + 1 / 2), 2 * Real.pi / L * ((k.2 : ℝ) + 1 / 2))
      rw [add_comm (1 / 2 : ℝ) (k.1 : ℝ), add_comm (1 / 2 : ℝ) (k.2 : ℝ)]
    rw [hq]
    simp only [F]
    congr 2
    simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg]
    push_cast
    ring
  simp_rw [hS] at hP
  have hsupp : ∀ k ∉ irModes c0 L, F k = 0 := by
    intro k hk
    simp only [F, hz _ (le_planeNorm_of_not_mem_irModes hc hL hk), zero_mul]
  rw [tsum_eq_sum hsupp] at hP
  let e := finTwoArrowEquiv ℤ
  have hRHS := e.tsum_eq (fun k : ℤ × ℤ =>
    (L : ℂ) ^ 2 * shellInverseFourierInterpolation m
      (-(-x + (L * (k.1 : ℝ), L * (k.2 : ℝ)))) * imageSign k)
  have hP' : ∑ k ∈ irModes c0 L, F k =
      (L : ℂ) ^ 2 * ∑' k : ℤ × ℤ, imageSign k *
        shellInverseFourierInterpolation m (x - (L * (k.1 : ℝ), L * (k.2 : ℝ))) := by
    rw [← tsum_mul_left]
    refine hP.trans (hRHS.trans (tsum_congr fun k => ?_))
    rw [neg_add, neg_neg, ← sub_eq_add_neg]
    ring
  change (((L ^ 2)⁻¹ : ℝ) : ℂ) * ∑ k ∈ irModes c0 L, F k = _
  rw [hP', ← mul_assoc]
  have hL2 : ((L : ℂ) ^ 2) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  push_cast
  rw [inv_mul_cancel₀ hL2, one_mul]

variable (P : GMT20Parameters) (c0 : ℝ)

/-- Every single-scale multiplier vanishes for `|q| ≥ c₀`. -/
theorem shellMultiplier_eq_zero_of_le (hc : 0 < c0) (j : ℕ) (z : ℂ) (w : ℤˣ) {q : ℝ × ℝ}
    (hq : c0 ≤ planeNorm q) : P.shellMultiplier c0 j z w q = 0 := by
  have hj : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hs : P.irShell c0 j q = 0 := by
    unfold irShell irCutoff irProfile
    have hq0 : 0 ≤ planeNorm q := planeNorm_nonneg q
    have h1 : 2 ≤ 2 * ((2 : ℝ) ^ j * planeNorm q) / c0 := by
      rw [le_div_iff₀ hc]; nlinarith
    have h2 : 2 ≤ 2 * ((2 : ℝ) ^ (j + 1) * planeNorm q) / c0 := by
      rw [le_div_iff₀ hc, pow_succ]; nlinarith
    rw [P.chi.eq_zero _ h1, P.chi.eq_zero _ h2, sub_self]
  simp [shellMultiplier, absorbedShell, hs]

/-- **The image identity for the single-scale propagator** (PROVEN, premise: smoothness of the
multiplier). -/
theorem positionPropagator_eq_image (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (j : ℕ) (z : ℂ)
    (w : ℤˣ) (hm : ContDiff ℝ ∞ (P.shellMultiplier c0 j z w)) (x : ℝ × ℝ) :
    P.positionPropagator c0 L j z w x =
      ∑' k : ℤ × ℤ, imageSign k * shellInverseFourierInterpolation (P.shellMultiplier c0 j z w)
        (x - (L * (k.1 : ℝ), L * (k.2 : ℝ))) :=
  irModeSum_eq_image hc _ hm (fun _ hq => P.shellMultiplier_eq_zero_of_le c0 hc j z w hq) hL x

/-- **The image identity for the first-shell propagator** (PROVEN, no premise). -/
theorem positionPropagator_zero_eq_image (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (w : ℤˣ)
    (x : ℝ × ℝ) :
    P.positionPropagator c0 L 0 0 w x =
      ∑' k : ℤ × ℤ, imageSign k * shellInverseFourierInterpolation (P.shellMultiplier c0 0 0 w)
        (x - (L * (k.1 : ℝ), L * (k.2 : ℝ))) :=
  P.positionPropagator_eq_image c0 hc hL 0 0 w (P.contDiff_shellMultiplier_zero c0 hc w) x

end GMT20Parameters

end TiltedIsing.Impl.Reference
