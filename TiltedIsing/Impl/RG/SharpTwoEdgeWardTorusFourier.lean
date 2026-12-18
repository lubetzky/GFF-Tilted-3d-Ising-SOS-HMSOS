-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20FiniteModelInteraction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic

/-! # Fourier coefficients of the periodized Gaussian on the reference torus

The base model `Reference/GMT20FiniteModel*` writes the interaction (4.11) in position space with
the periodized potential `v_L(x) = Σ_{m ∈ ℤ²} v(x + (Mᵀ)⁻¹ L m)`, `v(x) = v₀(Mᵀx)`,
`v₀(y) = π⁻¹e^{-|y|²}` (manuscript §5.7.2 [`sec:height-covariance`]), and integrates over `Λ = (Mᵀ)⁻¹[0,L]²`. The project's
Ward model writes it in Fourier space with the samples `v̂₀((2π/L)p) = e^{-|2πp/L|²/4}`. This file
proves the two Fourier identities connecting them.

* `torusIntegral_character_mul_periodizedPotential`: for every `q ∈ ℤ²`,
 `∫_Λ e^{-i M ξ_q · x} v_L(x) dx = v̂₀(ξ_q) = e^{-|ξ_q|²/4}`, `ξ_q = (2π/L) q`.
* `torusIntegral_periodizedPotential_modePhase`: the double integral
 `∫_Λ dx ∫_Λ dy v_L(x - y) e^{ik_{n₁}x}e^{-ik_{n₂}x}e^{ik_{n₃}y}e^{-ik_{n₄}y}` equals
 `L² e^{-|ξ_{n₁-n₂}|²/4}` if `n₁ - n₂ + n₃ - n₄ = 0` and `0` otherwise.

Method: in the adapted coordinates `u = Mᵀx` everything factorizes into one-dimensional
integrals over `[0, L]`; the one-dimensional periodized Gaussian `G_L(s) = Σ_m e^{-(s+Lm)²}` is
unfolded over the tiling of `ℝ` by the intervals `(mL, (m+1)L]` (`hasSum_integral_iUnion`), and
the Gaussian Fourier transform is Mathlib's `fourierIntegral_gaussian`.

## `torusIntegral_character_mul_periodizedPotential` (PROVED)

* Source: GMT20 (4.11)–(4.12) (`v(x) = v₀(Mᵀx)`, `∫v = 1`, the potential `v(x - y)` on
 `Λ = (Mᵀ)⁻¹𝕋_L`, read as the periodization of convention C1 / ); manuscript
 §5.7.2 [`sec:height-covariance`] (`v₀(y) = π⁻¹e^{-|y|²}`).
* Lean: `∀ P L (hL: 0 < L) (q: ℤ × ℤ)`, `P.torusIntegral L (x ↦ e^{-i (M ξ_q)·x} v_L(x)) =
 e^{-(ξ_q)₁²/4} e^{-(ξ_q)₂²/4}`, `ξ_q = (2π/L) q`. No premise beyond `0 < L`.
* The double-integral form used by the interaction is `torusIntegral_periodizedPotential_modePhase`.
-/

@[expose] public section

open MeasureTheory Set Complex Function
open scoped Real

namespace TiltedIsing.Impl.RG

/-! ### One dimension -/

/-- The one-dimensional periodized Gaussian `G_L(s) = Σ_{m ∈ ℤ} e^{-(s + L m)²}`. -/
noncomputable def periodizedGaussianOne (L s : ℝ) : ℝ :=
  ∑' m : ℤ, Real.exp (-(s + L * m) ^ 2)

/-- The character `t ↦ e^{i (2π/L) b t}` of `ℝ / Lℤ`. -/
noncomputable def circleCharacter (L : ℝ) (b : ℤ) (t : ℝ) : ℂ :=
  cexp (((2 * π / L * b * t : ℝ) : ℂ) * I)

theorem circleCharacter_continuous (L : ℝ) (b : ℤ) : Continuous (circleCharacter L b) := by
  unfold circleCharacter; fun_prop

theorem norm_circleCharacter (L : ℝ) (b : ℤ) (t : ℝ) : ‖circleCharacter L b t‖ = 1 :=
  norm_exp_ofReal_mul_I _

theorem circleCharacter_add_mul {L : ℝ} (hL : L ≠ 0) (b m : ℤ) (t : ℝ) :
    circleCharacter L b (t + L * m) = circleCharacter L b t := by
  unfold circleCharacter
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have h : ((2 * π / L * b * (t + L * m) : ℝ) : ℂ) * I =
      ((2 * π / L * b * t : ℝ) : ℂ) * I + ((b * m : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; field_simp
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem circleCharacter_mul (L : ℝ) (a b : ℤ) (t : ℝ) :
    circleCharacter L a t * circleCharacter L b t = circleCharacter L (a + b) t := by
  unfold circleCharacter
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem circleCharacter_sub (L : ℝ) (b : ℤ) (s t : ℝ) :
    circleCharacter L b t = circleCharacter L b s * circleCharacter L (-b) (s - t) := by
  unfold circleCharacter
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem circleCharacter_zero (L t : ℝ) : circleCharacter L 0 t = 1 := by
  simp [circleCharacter]

/-- **Orthogonality** of the characters on `[0, L]`. -/
theorem intervalIntegral_circleCharacter {L : ℝ} (hL : 0 < L) (c : ℤ) :
    ∫ t in (0 : ℝ)..L, circleCharacter L c t = if c = 0 then (L : ℂ) else 0 := by
  split_ifs with hc
  · subst hc; simp [circleCharacter_zero]
  · have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    have hκ : ((2 * π / L * c : ℝ) : ℂ) * I ≠ 0 := by
      refine mul_ne_zero ?_ I_ne_zero
      have : (2 * π / L * c : ℝ) ≠ 0 := mul_ne_zero (by positivity) hc'
      exact_mod_cast this
    have hfun : (fun t : ℝ => circleCharacter L c t) =
        fun t : ℝ => cexp ((((2 * π / L * c : ℝ) : ℂ) * I) * t) := by
      funext t; unfold circleCharacter; congr 1; push_cast; ring
    rw [hfun, integral_exp_mul_complex hκ]
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have h1 : cexp ((((2 * π / L * c : ℝ) : ℂ) * I) * (L : ℂ)) = 1 := by
      have h : (((2 * π / L * c : ℝ) : ℂ) * I) * (L : ℂ) = (c : ℂ) * (2 * π * I) := by
        push_cast; field_simp
      rw [h, Complex.exp_int_mul_two_pi_mul_I]
    rw [h1]
    simp

theorem periodizedGaussianOne_periodic (L : ℝ) :
    Function.Periodic (periodizedGaussianOne L) L := by
  intro s
  unfold periodizedGaussianOne
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun m => ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  ring_nf

/-- `G_L` is continuous (locally uniform convergence of the Gaussian series). -/
theorem periodizedGaussianOne_continuous {L : ℝ} (hL : L ≠ 0) :
    Continuous (periodizedGaussianOne L) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have hc : 0 < L ^ 2 / 2 := by positivity
  have hbound : ∀ (m : ℤ), ∀ s ∈ Ioo (s₀ - 1) (s₀ + 1),
      ‖Real.exp (-(s + L * m) ^ 2)‖ ≤
        Real.exp ((|s₀| + 1) ^ 2) * Real.exp (-(L ^ 2 / 2) * (m : ℝ) ^ 2) := by
    intro m s hs
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
    have h1 : |s| ≤ |s₀| + 1 := by
      have := abs_add_le s₀ (s - s₀)
      rw [add_sub_cancel] at this
      have h2 : |s - s₀| < 1 := abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
      linarith
    have h3 : s ^ 2 ≤ (|s₀| + 1) ^ 2 := by
      rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) h1 2
    nlinarith [sq_nonneg (s + L * m / 2)]
  show ContinuousAt (fun s => ∑' m : ℤ, Real.exp (-(s + L * m) ^ 2)) s₀
  refine (continuousOn_tsum (f := fun (m : ℤ) (s : ℝ) => Real.exp (-(s + L * m) ^ 2))
    (fun m => (by fun_prop : Continuous fun s : ℝ =>
      Real.exp (-(s + L * (m : ℝ)) ^ 2)).continuousOn)
    ((TiltedIsing.Impl.Reference.GMT20Parameters.summable_int_exp_neg_mul_sq hc).mul_left
      (Real.exp ((|s₀| + 1) ^ 2))) hbound).continuousAt ?_
  exact Ioo_mem_nhds (by linarith) (by linarith)

/-- **The shift**: `∫_0^L G_L(s - t) e_b(t) dt = e_b(s) ∫_0^L G_L(r) e_{-b}(r) dr`. -/
theorem intervalIntegral_periodizedGaussianOne_sub {L : ℝ} (hL : 0 < L) (b : ℤ) (s : ℝ) :
    ∫ t in (0 : ℝ)..L, (periodizedGaussianOne L (s - t) : ℂ) * circleCharacter L b t =
      circleCharacter L b s *
        ∫ r in (0 : ℝ)..L, (periodizedGaussianOne L r : ℂ) * circleCharacter L (-b) r := by
  set g : ℝ → ℂ := fun r => (periodizedGaussianOne L r : ℂ) * circleCharacter L (-b) r
  have hper : Function.Periodic g L := by
    intro r
    simp only [g]
    rw [periodizedGaussianOne_periodic L r,
      show r + L = r + L * ((1 : ℤ) : ℝ) by push_cast; ring,
      circleCharacter_add_mul hL.ne' (-b) 1 r]
  have h1 : (fun t => (periodizedGaussianOne L (s - t) : ℂ) * circleCharacter L b t) =
      fun t => circleCharacter L b s * g (s - t) := by
    funext t
    simp only [g]
    rw [circleCharacter_sub L b s t]
    ring
  rw [h1, intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_comp_sub_left g s, sub_zero]
  have h := hper.intervalIntegral_add_eq (s - L) 0
  simpa only [sub_add_cancel, zero_add] using h

/-- Shifting a set integral over `(0, L]` by `L m`. -/
theorem setIntegral_Ioc_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) (f : ℝ → E) (m : ℤ) :
    ∫ t in Ioc (0 : ℝ) L, f (t + L * m) = ∫ s in Ioc (0 + m • L) (0 + (m + 1) • L), f s := by
  have h1 : (0 : ℝ) + L * m = 0 + m • L := by rw [zsmul_eq_mul]; ring
  have h2 : L + L * m = 0 + (m + 1) • L := by rw [zsmul_eq_mul]; push_cast; ring
  rw [← intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_of_le (by linarith), h1, h2]

/-- The one-dimensional Gaussian Fourier transform in the circle-character convention. -/
theorem integral_exp_neg_sq_mul_circleCharacter (L : ℝ) (b : ℤ) :
    ∫ s : ℝ, (Real.exp (-s ^ 2) : ℂ) * circleCharacter L (-b) s =
      (π : ℂ) ^ (1 / 2 : ℂ) * cexp (-((2 * π / L * b : ℝ) : ℂ) ^ 2 / 4) := by
  have h := fourierIntegral_gaussian (b := 1) (by simp) (-((2 * π / L * b : ℝ) : ℂ))
  simp only [div_one, mul_one, neg_sq] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [circleCharacter, Complex.ofReal_exp]
  rw [mul_comm]
  congr 2 <;> push_cast <;> ring

private theorem integrable_exp_neg_sq_mul_circleCharacter (L : ℝ) (b : ℤ) :
    Integrable fun s : ℝ => (Real.exp (-s ^ 2) : ℂ) * circleCharacter L (-b) s := by
  have hg : Integrable fun s : ℝ => Real.exp (-1 * s ^ 2) := integrable_exp_neg_mul_sq one_pos
  refine hg.mono' ((Complex.continuous_ofReal.comp (by fun_prop)).mul
    (circleCharacter_continuous L (-b))).aestronglyMeasurable (Filter.Eventually.of_forall
      fun s => ?_)
  rw [norm_mul, norm_circleCharacter, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  simp

/-- **Unfolding**: `∫_0^L G_L(t) e^{-i(2π/L)bt} dt = v̂(2πb/L)` with the one-dimensional
Gaussian transform `√π e^{-(2πb/L)²/4}`. -/
theorem intervalIntegral_periodizedGaussianOne_mul {L : ℝ} (hL : 0 < L) (b : ℤ) :
    ∫ t in (0 : ℝ)..L, (periodizedGaussianOne L t : ℂ) * circleCharacter L (-b) t =
      (π : ℂ) ^ (1 / 2 : ℂ) * cexp (-((2 * π / L * b : ℝ) : ℂ) ^ 2 / 4) := by
  set g : ℝ → ℂ := fun s => (Real.exp (-s ^ 2) : ℂ) * circleCharacter L (-b) s with hg
  set I' : ℤ → Set ℝ := fun m => Ioc (0 + m • L) (0 + (m + 1) • L) with hI'
  have hcover : (⋃ m, I' m) = univ := iUnion_Ioc_add_zsmul hL 0
  have hdisj : Pairwise (Disjoint on I') := pairwise_disjoint_Ioc_add_zsmul 0 L
  -- the tiling of `∫_ℝ g`
  have hsum : HasSum (fun m => ∫ s in I' m, g s) (∫ s, g s) := by
    have h := hasSum_integral_iUnion (μ := volume) (f := g) (fun m => measurableSet_Ioc) hdisj
      (by rw [hcover]; exact (integrable_exp_neg_sq_mul_circleCharacter L b).integrableOn)
    rwa [hcover, Measure.restrict_univ] at h
  -- the tiling of `∫_ℝ e^{-s²}`, for the summability of the norms
  have hsumN : HasSum (fun m => ∫ s in I' m, Real.exp (-s ^ 2)) (∫ s, Real.exp (-s ^ 2)) := by
    have hi : Integrable fun s : ℝ => Real.exp (-s ^ 2) := by
      simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
    have h := hasSum_integral_iUnion (μ := volume) (f := fun s : ℝ => Real.exp (-s ^ 2))
      (fun m => measurableSet_Ioc) hdisj (by rw [hcover]; exact hi.integrableOn)
    rwa [hcover, Measure.restrict_univ] at h
  set F : ℤ → ℝ → ℂ := fun m t => (Real.exp (-(t + L * m) ^ 2) : ℂ) * circleCharacter L (-b) t
  have hF : ∀ m t, F m t = g (t + L * m) := fun m t => by
    simp only [F, g]; rw [circleCharacter_add_mul hL.ne']
  have hFint : ∀ m, Integrable (F m) (volume.restrict (Ioc 0 L)) := fun m =>
    (((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (circleCharacter_continuous L (-b))).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hFnorm : ∀ m t, ‖F m t‖ = Real.exp (-(t + L * m) ^ 2) := fun m t => by
    simp only [F]
    rw [norm_mul, norm_circleCharacter, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hFsum : Summable fun m => ∫ t, ‖F m t‖ ∂(volume.restrict (Ioc 0 L)) := by
    refine hsumN.summable.congr fun m => ?_
    simp_rw [hFnorm]
    exact (setIntegral_Ioc_shift hL (fun s => Real.exp (-s ^ 2)) m).symm
  have hpoint : ∀ t, (periodizedGaussianOne L t : ℂ) * circleCharacter L (-b) t =
      ∑' m, F m t := fun t => by
    simp only [periodizedGaussianOne, F]
    rw [Complex.ofReal_tsum, tsum_mul_right]
  rw [intervalIntegral.integral_of_le hL.le]
  simp_rw [hpoint]
  rw [← integral_tsum_of_summable_integral_norm hFint hFsum,
    ← integral_exp_neg_sq_mul_circleCharacter,
    ← hsum.tsum_eq]
  refine tsum_congr fun m => ?_
  simp_rw [hF]
  exact setIntegral_Ioc_shift hL g m

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (P : GMT20Parameters)

/-! ### Two dimensions: the reference torus in adapted coordinates -/

/-- Box integrals of products factorize. -/
theorem setIntegral_box_mul {L : ℝ} (hL : 0 ≤ L) (f g : ℝ → ℂ) :
    ∫ u in Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) L, f u.1 * g u.2 =
      (∫ t in (0 : ℝ)..L, f t) * ∫ t in (0 : ℝ)..L, g t := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul,
    intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]

theorem chartTranspose_sub (x y : ℝ × ℝ) :
    P.chartTranspose (x - y) = P.chartTranspose x - P.chartTranspose y := by
  unfold chartTranspose
  ext <;> simp <;> ring

theorem chartInvTranspose_sub (u u' : ℝ × ℝ) :
    P.chartInvTranspose (u - u') = P.chartInvTranspose u - P.chartInvTranspose u' := by
  unfold chartInvTranspose
  ext <;> simp <;> ring

/-- In adapted coordinates the periodized potential is `π⁻¹ G_L(u₁) G_L(u₂)`. -/
theorem periodizedPotential_chartInvTranspose {L : ℝ} (hL : L ≠ 0) (u : ℝ × ℝ) :
    P.periodizedPotential L (P.chartInvTranspose u) =
      π⁻¹ * (periodizedGaussianOne L u.1 * periodizedGaussianOne L u.2) := by
  have hterm : ∀ m : ℤ × ℤ,
      P.adaptedPotential (P.chartInvTranspose u + P.chartInvTranspose (L * m.1, L * m.2)) =
        π⁻¹ * (Real.exp (-(u.1 + L * m.1) ^ 2) * Real.exp (-(u.2 + L * m.2) ^ 2)) := by
    intro m
    unfold adaptedPotential gaussianPotential
    rw [chartTranspose_add, chartTranspose_chartInvTranspose, chartTranspose_chartInvTranspose,
      ← Real.exp_add]
    congr 2
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  unfold periodizedPotential periodizedGaussianOne
  simp_rw [hterm]
  rw [tsum_mul_left]
  congr 1
  have hn : ∀ a : ℝ, Summable fun n : ℤ => ‖Real.exp (-(a + L * n) ^ 2)‖ := fun a => by
    simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using
      summable_int_exp_neg_sq_shift a hL
  rw [tsum_mul_tsum_of_summable_norm (hn u.1) (hn u.2)]

/-- The phase of the pair `ψ⁺_{n}ψ⁻_{n'}` at `x = (Mᵀ)⁻¹u` is the product of two circle
characters of the difference `n - n'`. -/
theorem modePhase_mul_chartInvTranspose (L : ℝ) (n n' : ℤ × ℤ) (u : ℝ × ℝ) :
    P.modePhase L true n (P.chartInvTranspose u) * P.modePhase L false n' (P.chartInvTranspose u) =
      circleCharacter L (n.1 - n'.1) u.1 * circleCharacter L (n.2 - n'.2) u.2 := by
  unfold modePhase modeMomentum circleCharacter
  rw [dot_chart_chartInvTranspose, dot_chart_chartInvTranspose]
  simp only [if_true, Bool.false_eq_true, if_false]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold adaptedMode dot
  push_cast
  ring

/-- The phase `e^{-i M ξ_q · x}` at `x = (Mᵀ)⁻¹u`. -/
theorem character_chartInvTranspose (L : ℝ) (q : ℤ × ℤ) (u : ℝ × ℝ) :
    cexp (-I * (dot (P.chart ((2 * π / L) • ((q.1 : ℝ), (q.2 : ℝ)))) (P.chartInvTranspose u) : ℂ)) =
      circleCharacter L (-q.1) u.1 * circleCharacter L (-q.2) u.2 := by
  rw [dot_chart_chartInvTranspose]
  unfold circleCharacter dot
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

private theorem pi_cpow_half_mul_self :
    (π : ℂ)⁻¹ * ((π : ℂ) ^ (1 / 2 : ℂ) * (π : ℂ) ^ (1 / 2 : ℂ)) = 1 := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← Complex.cpow_add _ _ hπ]
  norm_num

/-- **The Fourier coefficients of the periodized potential**: for every `q ∈ ℤ²`,
`∫_Λ e^{-i M ξ_q·x} v_L(x) dx = e^{-|ξ_q|²/4} = v̂₀(ξ_q)`, `ξ_q = (2π/L) q`. -/
theorem torusIntegral_character_mul_periodizedPotential {L : ℝ} (hL : 0 < L) (q : ℤ × ℤ) :
    P.torusIntegral L (fun x =>
      cexp (-I * (dot (P.chart ((2 * π / L) • ((q.1 : ℝ), (q.2 : ℝ)))) x : ℂ)) *
        (P.periodizedPotential L x : ℂ)) =
      cexp (-((2 * π / L * q.1 : ℝ) : ℂ) ^ 2 / 4) *
        cexp (-((2 * π / L * q.2 : ℝ) : ℂ) ^ 2 / 4) := by
  unfold torusIntegral
  have hpt : ∀ u : ℝ × ℝ,
      cexp (-I * (dot (P.chart ((2 * π / L) • ((q.1 : ℝ), (q.2 : ℝ))))
          (P.chartInvTranspose u) : ℂ)) * (P.periodizedPotential L (P.chartInvTranspose u) : ℂ) =
        (π : ℂ)⁻¹ * (((periodizedGaussianOne L u.1 : ℂ) * circleCharacter L (-q.1) u.1) *
          ((periodizedGaussianOne L u.2 : ℂ) * circleCharacter L (-q.2) u.2)) := by
    intro u
    rw [character_chartInvTranspose, periodizedPotential_chartInvTranspose P hL.ne']
    push_cast
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    setIntegral_box_mul hL.le
      (fun t => (periodizedGaussianOne L t : ℂ) * circleCharacter L (-q.1) t)
      (fun t => (periodizedGaussianOne L t : ℂ) * circleCharacter L (-q.2) t),
    intervalIntegral_periodizedGaussianOne_mul hL, intervalIntegral_periodizedGaussianOne_mul hL]
  linear_combination (cexp (-((2 * π / L * q.1 : ℝ) : ℂ) ^ 2 / 4) *
    cexp (-((2 * π / L * q.2 : ℝ) : ℂ) ^ 2 / 4)) * pi_cpow_half_mul_self

/-- `x ↦ v_L((Mᵀ)⁻¹u)` is continuous. -/
theorem continuous_periodizedPotential_chartInvTranspose {L : ℝ} (hL : L ≠ 0) :
    Continuous fun u => P.periodizedPotential L (P.chartInvTranspose u) := by
  have h : (fun u => P.periodizedPotential L (P.chartInvTranspose u)) = fun u =>
      π⁻¹ * (periodizedGaussianOne L u.1 * periodizedGaussianOne L u.2) :=
    funext fun u => P.periodizedPotential_chartInvTranspose hL u
  rw [h]
  have hG := periodizedGaussianOne_continuous hL
  fun_prop

theorem continuous_chartInvTranspose : Continuous P.chartInvTranspose := by
  unfold chartInvTranspose; fun_prop

theorem continuous_modePhase (L : ℝ) (plus : Bool) (n : ℤ × ℤ) :
    Continuous (P.modePhase L plus n) := by
  unfold modePhase dot; fun_prop

/-- **The inner integral**: for `x = (Mᵀ)⁻¹u`,
`∫_Λ dy v_L(x - y) e^{ik_{n₁}x}e^{-ik_{n₂}x}e^{ik_{n₃}y}e^{-ik_{n₄}y}` is
`e^{-|ξ_{n₃-n₄}|²/4}` times the character of `n₁ - n₂ + n₃ - n₄` at `u`. -/
theorem torusIntegral_periodizedPotential_modePhase_inner {L : ℝ} (hL : 0 < L)
    (n₁ n₂ n₃ n₄ : ℤ × ℤ) (u : ℝ × ℝ) :
    P.torusIntegral L (fun y =>
      (P.periodizedPotential L (P.chartInvTranspose u - y) : ℂ) *
        (P.modePhase L true n₁ (P.chartInvTranspose u) *
            P.modePhase L false n₂ (P.chartInvTranspose u) *
          (P.modePhase L true n₃ y * P.modePhase L false n₄ y))) =
      (cexp (-((2 * π / L * ((n₃.1 - n₄.1 : ℤ) : ℝ) : ℝ) : ℂ) ^ 2 / 4) *
        cexp (-((2 * π / L * ((n₃.2 - n₄.2 : ℤ) : ℝ) : ℝ) : ℂ) ^ 2 / 4)) *
      (circleCharacter L (n₁.1 - n₂.1 + (n₃.1 - n₄.1)) u.1 *
        circleCharacter L (n₁.2 - n₂.2 + (n₃.2 - n₄.2)) u.2) := by
  unfold torusIntegral
  set a₁ : ℤ := n₁.1 - n₂.1 with ha₁
  set a₂ : ℤ := n₁.2 - n₂.2 with ha₂
  set b₁ : ℤ := n₃.1 - n₄.1 with hb₁
  set b₂ : ℤ := n₃.2 - n₄.2 with hb₂
  set E : ℂ := cexp (-((2 * π / L * (b₁ : ℝ) : ℝ) : ℂ) ^ 2 / 4) *
    cexp (-((2 * π / L * (b₂ : ℝ) : ℝ) : ℂ) ^ 2 / 4) with hE
  have hpt : ∀ u' : ℝ × ℝ,
      (P.periodizedPotential L (P.chartInvTranspose u - P.chartInvTranspose u') : ℂ) *
        (P.modePhase L true n₁ (P.chartInvTranspose u) *
            P.modePhase L false n₂ (P.chartInvTranspose u) *
          (P.modePhase L true n₃ (P.chartInvTranspose u') *
            P.modePhase L false n₄ (P.chartInvTranspose u'))) =
      ((π : ℂ)⁻¹ * (circleCharacter L a₁ u.1 * circleCharacter L a₂ u.2)) *
        (((periodizedGaussianOne L (u.1 - u'.1) : ℂ) * circleCharacter L b₁ u'.1) *
          ((periodizedGaussianOne L (u.2 - u'.2) : ℂ) * circleCharacter L b₂ u'.2)) := by
    intro u'
    rw [← chartInvTranspose_sub, periodizedPotential_chartInvTranspose P hL.ne',
      modePhase_mul_chartInvTranspose, modePhase_mul_chartInvTranspose]
    simp only [Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    setIntegral_box_mul hL.le
      (fun t => (periodizedGaussianOne L (u.1 - t) : ℂ) * circleCharacter L b₁ t)
      (fun t => (periodizedGaussianOne L (u.2 - t) : ℂ) * circleCharacter L b₂ t),
    intervalIntegral_periodizedGaussianOne_sub hL, intervalIntegral_periodizedGaussianOne_sub hL,
    intervalIntegral_periodizedGaussianOne_mul hL, intervalIntegral_periodizedGaussianOne_mul hL,
    ← circleCharacter_mul, ← circleCharacter_mul]
  linear_combination (E * circleCharacter L a₁ u.1 * circleCharacter L b₁ u.1 *
    circleCharacter L a₂ u.2 * circleCharacter L b₂ u.2) * pi_cpow_half_mul_self

/-- **The double integral of the quartic phases against the periodized potential**:
`∫_Λ dx ∫_Λ dy v_L(x - y) e^{ik_{n₁}x}e^{-ik_{n₂}x}e^{ik_{n₃}y}e^{-ik_{n₄}y}` is
`L² e^{-|ξ_{n₁-n₂}|²/4}` when `n₁ - n₂ + n₃ - n₄ = 0` and `0` otherwise. -/
theorem torusIntegral_periodizedPotential_modePhase {L : ℝ} (hL : 0 < L)
    (n₁ n₂ n₃ n₄ : ℤ × ℤ) :
    P.torusIntegral L (fun x => P.torusIntegral L (fun y =>
      (P.periodizedPotential L (x - y) : ℂ) *
        (P.modePhase L true n₁ x * P.modePhase L false n₂ x *
          (P.modePhase L true n₃ y * P.modePhase L false n₄ y)))) =
      if n₁ - n₂ + (n₃ - n₄) = 0 then
        (L : ℂ) ^ 2 * (cexp (-((2 * π / L * ((n₁.1 - n₂.1 : ℤ) : ℝ) : ℝ) : ℂ) ^ 2 / 4) *
          cexp (-((2 * π / L * ((n₁.2 - n₂.2 : ℤ) : ℝ) : ℝ) : ℂ) ^ 2 / 4))
      else 0 := by
  rw [torusIntegral]
  rw [integral_congr_ae (Filter.Eventually.of_forall
      (P.torusIntegral_periodizedPotential_modePhase_inner hL n₁ n₂ n₃ n₄)),
    integral_const_mul,
    setIntegral_box_mul hL.le (circleCharacter L (n₁.1 - n₂.1 + (n₃.1 - n₄.1)))
      (circleCharacter L (n₁.2 - n₂.2 + (n₃.2 - n₄.2))),
    intervalIntegral_circleCharacter hL, intervalIntegral_circleCharacter hL]
  have hcond : n₁ - n₂ + (n₃ - n₄) = 0 ↔
      n₁.1 - n₂.1 + (n₃.1 - n₄.1) = 0 ∧ n₁.2 - n₂.2 + (n₃.2 - n₄.2) = 0 := by
    rw [Prod.ext_iff]
    simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub, Prod.fst_zero,
      Prod.snd_zero]
  by_cases h1 : n₁.1 - n₂.1 + (n₃.1 - n₄.1) = 0 <;>
    by_cases h2 : n₁.2 - n₂.2 + (n₃.2 - n₄.2) = 0
  · rw [if_pos h1, if_pos h2, if_pos (hcond.mpr ⟨h1, h2⟩)]
    have e1 : n₃.1 - n₄.1 = -(n₁.1 - n₂.1) := by omega
    have e2 : n₃.2 - n₄.2 = -(n₁.2 - n₂.2) := by omega
    rw [e1, e2]
    push_cast
    ring
  · rw [if_neg h2, if_neg fun h => h2 (hcond.mp h).2]; ring
  · rw [if_neg h1, if_neg fun h => h1 (hcond.mp h).1]; ring
  · rw [if_neg h1, if_neg fun h => h1 (hcond.mp h).1]; ring

end TiltedIsing.Impl.Reference.GMT20Parameters
