-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic

/-!
# Signed Fourier mesh estimate for the scale-zero kinetic jet

The four antiperiodic probes in the second gradient coordinate cancel the
constant term of the pinned Fourier kernel. A second absolute moment
then controls their difference from its first moment at order `L⁻¹`.
The sign of the pinned displacement is fixed by the phase
`exp(i q · (x₊ - x₋))` of GMT20 (4.7).
-/

@[expose] public section

open Asymptotics Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock

private theorem norm_exp_imaginary_sub_linear_le (s : ℝ) :
    ‖Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)‖ ≤ 3 * |s| ^ 2 := by
  have hs : ‖Complex.I * (s : ℂ)‖ = |s| := by
    simp [Complex.norm_real, Real.norm_eq_abs]
  by_cases h : |s| ≤ 1
  · have he := Complex.norm_exp_sub_one_sub_id_le (hs.trans_le h)
    rw [hs] at he
    nlinarith [sq_nonneg |s|]
  · have he : ‖Complex.exp (Complex.I * (s : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    calc
      _ ≤ ‖Complex.exp (Complex.I * (s : ℂ))‖ + ‖(1 : ℂ)‖ + ‖Complex.I * (s : ℂ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ = 2 + |s| := by rw [he, norm_one, hs]; norm_num
      _ ≤ 3 * |s| ^ 2 := by
        have hb : 1 < |s| := lt_of_not_ge h
        nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (abs_nonneg s)]

/-- The Fourier test in the pinned relative coordinate of GMT20 (4.7). -/
noncomputable def twoPointFourierPhase (q x : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * (dot q x : ℂ))

private theorem fourModeAngles (L : ℝ) (n : ℤ × ℤ) (x : ℝ × ℝ) :
    dot (adaptedMode L n) x =
      (2 * (n.1 : ℝ) + 1) * (Real.pi / L * x.1) +
      (2 * (n.2 : ℝ) + 1) * (Real.pi / L * x.2) := by
  simp only [dot, adaptedMode]
  ring

/-- The signed four-mode phase approximates the second first-moment test.
This is a global bound in the displacement, including the tails of the
position-space measure. -/
theorem norm_fourModeTwo_sub_linear_le {L : ℝ} (hL : 0 < L) (x : ℝ × ℝ) :
    ‖(L / (4 * Real.pi)) •
      (twoPointFourierPhase (adaptedMode L (0, 0)) x -
        twoPointFourierPhase (adaptedMode L (0, -1)) x +
        twoPointFourierPhase (adaptedMode L (-1, 0)) x -
        twoPointFourierPhase (adaptedMode L (-1, -1)) x) - Complex.I * (x.2 : ℂ)‖ ≤
      (6 * Real.pi / L) * ‖x‖ ^ 2 := by
  let a := Real.pi / L * x.1
  let b := Real.pi / L * x.2
  let R := fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)) - 1 - Complex.I * (s : ℂ)
  have hcomb : (L / (4 * Real.pi)) •
      (twoPointFourierPhase (adaptedMode L (0, 0)) x -
        twoPointFourierPhase (adaptedMode L (0, -1)) x +
        twoPointFourierPhase (adaptedMode L (-1, 0)) x -
        twoPointFourierPhase (adaptedMode L (-1, -1)) x) - Complex.I * (x.2 : ℂ) =
      (L / (4 * Real.pi)) • (R (a + b) - R (a - b) + R (-a + b) - R (-a - b)) := by
    simp only [twoPointFourierPhase, fourModeAngles, Int.cast_zero, Int.cast_neg, Int.cast_one,
      mul_zero, zero_add, one_mul]
    norm_num
    have hphase (s : ℝ) :
        Complex.exp (Complex.I * (s : ℂ)) = R s + 1 + Complex.I * (s : ℂ) := by
      dsimp [R]
      ring
    have h₁ := hphase (a + b)
    have h₂ := hphase (a - b)
    have h₃ := hphase (-a + b)
    have h₄ := hphase (-a - b)
    push_cast at h₁ h₂ h₃ h₄
    simp only [sub_eq_add_neg] at h₂ h₄
    have ha : (a : ℂ) = (Real.pi : ℂ) / L * (x.1 : ℂ) := by
      simp only [a, Complex.ofReal_mul, Complex.ofReal_div]
    have hb : (b : ℂ) = (Real.pi : ℂ) / L * (x.2 : ℂ) := by
      simp only [b, Complex.ofReal_mul, Complex.ofReal_div]
    rw [ha, hb] at h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring
  have hsum : ‖R (a + b) - R (a - b) + R (-a + b) - R (-a - b)‖ ≤
      12 * (a ^ 2 + b ^ 2) := by
    calc
      _ ≤ ‖R (a + b)‖ + ‖R (a - b)‖ + ‖R (-a + b)‖ + ‖R (-a - b)‖ := by
        exact (norm_sub_le _ _).trans
          (add_le_add_left ((norm_add_le _ _).trans
            (add_le_add_left (norm_sub_le _ _) _)) _)
      _ ≤ 3 * |a + b| ^ 2 + 3 * |a - b| ^ 2 +
          3 * |-a + b| ^ 2 + 3 * |-a - b| ^ 2 := by
        gcongr <;> exact norm_exp_imaginary_sub_linear_le _
      _ = _ := by simp only [sq_abs]; ring
  rw [hcomb, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < L / (4 * Real.pi))]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  have hx₁ : |x.1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_fst_le x
  have hx₂ : |x.2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_snd_le x
  have hsq : x.1 ^ 2 + x.2 ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg x.1) hx₁ 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg x.2) hx₂ 2
    simp only [sq_abs] at h₁ h₂
    linarith
  calc
    _ = (3 * Real.pi / L) * (x.1 ^ 2 + x.2 ^ 2) := by
      dsimp [a, b]
      field_simp
      ring
    _ ≤ (3 * Real.pi / L) * (2 * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

/-- Fourier transform of a pinned two-point coefficient measure. -/
noncomputable def twoPointFourier (μ : VectorMeasure (ℝ × ℝ) ℂ) (q : ℝ × ℝ) : ℂ :=
  ∫ᵛ x, twoPointFourierPhase q x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- The signed first moment in the second coordinate of the same Fourier convention. -/
noncomputable def twoPointFourierFirstMomentTwo (μ : VectorMeasure (ℝ × ℝ) ℂ) : ℂ :=
  ∫ᵛ x, Complex.I * (x.2 : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

private theorem norm_fourierIntegral_le_of_secondMoment
    (μ : VectorMeasure (ℝ × ℝ) ℂ)
    (hMoment : Integrable (fun x : ℝ × ℝ => ‖x‖ ^ 2) μ.variation)
    (f : ℝ × ℝ → ℂ) (hf : Continuous f) (K : ℝ)
    (hbound : ∀ x, ‖f x‖ ≤ K * ‖x‖ ^ 2) :
    ‖∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ≤
      K * ∫ x, ‖x‖ ^ 2 ∂μ.variation := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hBi : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simp [B]
  have hI : Integrable (fun x => ‖f x‖) μ.variation :=
    (hMoment.const_mul K).mono' hf.norm.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_norm] using hbound x)
  calc
    _ ≤ ‖B‖ * ∫ x, ‖f x‖ ∂μ.variation := VectorMeasure.norm_integral_le_integral_norm
    _ ≤ ∫ x, ‖f x‖ ∂μ.variation :=
      mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) hBi
    _ ≤ ∫ x, K * ‖x‖ ^ 2 ∂μ.variation := integral_mono hI (hMoment.const_mul _) hbound
    _ = _ := integral_const_mul _ _

/-- For a planar Fourier transform in the same convention, the second
partial derivative at zero is the signed first moment. -/
theorem twoPointFourier_hasDerivAt_axisTwo
    (μ : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hMoment : Integrable (fun x : ℝ × ℝ => ‖x‖ ^ 2) μ.variation) :
    HasDerivAt (fun t : ℝ => twoPointFourier μ (0, t)) (twoPointFourierFirstMomentTwo μ) 0 := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let E := fun t x => twoPointFourierPhase (0, t) x
  let D := fun x : ℝ × ℝ => Complex.I * (x.2 : ℂ)
  have hE (t : ℝ) : Continuous (E t) := by unfold E twoPointFourierPhase dot; fun_prop
  have hD : Continuous D := by unfold D; fun_prop
  have hEi (t : ℝ) : μ.Integrable (E t) := by
    refine (integrable_const (1 : ℝ)).mono' (hE t).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by simp [E, twoPointFourierPhase, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I]
  have hDi : μ.Integrable D := by
    refine ((integrable_const (1 : ℝ)).add hMoment).mono' hD.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      simp only [D, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Pi.add_apply]
      exact (norm_snd_le x).trans (by nlinarith [sq_nonneg (‖x‖ - 1)])
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add]
  refine (IsBigO.of_bound (3 * ∫ x, ‖x‖ ^ 2 ∂μ.variation) (Eventually.of_forall fun t => ?_)).trans_isLittleO
    (isLittleO_pow_id (by norm_num : 1 < 2))
  let F := E t - E 0 - t • D
  have hF : Continuous F := ((hE t).sub (hE 0)).sub (continuous_const.smul hD)
  have hread : (∫ᵛ x, F x ∂[B; μ]) =
      twoPointFourier μ (0, t) - twoPointFourier μ (0, 0) - t • twoPointFourierFirstMomentTwo μ := by
    dsimp only [F]
    rw [VectorMeasure.integral_sub ((hEi t).sub (hEi 0)) (hDi.smul t),
      VectorMeasure.integral_sub (hEi t) (hEi 0), VectorMeasure.integral_smul]
    rfl
  have hFbound (x : ℝ × ℝ) : ‖F x‖ ≤ (3 * t ^ 2) * ‖x‖ ^ 2 := by
    have hlinear : F x = Complex.exp (Complex.I * ((t * x.2 : ℝ) : ℂ)) -
        1 - Complex.I * ((t * x.2 : ℝ) : ℂ) := by
      simp only [F, E, D, Pi.sub_apply, Pi.smul_apply, twoPointFourierPhase, dot,
        zero_mul, zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        Complex.real_smul, Complex.ofReal_mul]
      ring
    rw [hlinear]
    refine (norm_exp_imaginary_sub_linear_le _).trans ?_
    have hx := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) 2
    rw [Real.norm_eq_abs, sq_abs] at hx
    rw [sq_abs, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  rw [← hread]
  refine (norm_fourierIntegral_le_of_secondMoment μ hMoment F hF _ hFbound).trans_eq ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
  ring

/-- On the actual scale-zero finite potential the mesh error is bounded
by the second absolute moment of its pinned two-point coefficient, once
the four Fourier evaluations have been identified. -/
theorem norm_finiteLocalValues_grad_two_sub_firstMoment_le_of_fourier
    (c : ℝ) {L : ℝ} (hL : 0 < L) (V : Alg (irDim c L)) (w : ℤˣ)
    (μ : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hMoment : Integrable (fun x : ℝ × ℝ => ‖x‖ ^ 2) μ.variation)
    (hFourier : ∀ n ∈ ({(0, 0), (0, -1), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)),
      twoPointKernel c L V n w = twoPointFourier μ (adaptedMode L n)) :
    ‖((finiteLocalValues c L V).grad w).2 - twoPointFourierFirstMomentTwo μ‖ ≤
      (6 * Real.pi / L) * ∫ x, ‖x‖ ^ 2 ∂μ.variation := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let phase := fun n x => twoPointFourierPhase (adaptedMode L n) x
  let D := fun x : ℝ × ℝ => Complex.I * (x.2 : ℂ)
  let r := L / (4 * Real.pi)
  let mesh := fun x => r • (phase (0, 0) x - phase (0, -1) x +
    phase (-1, 0) x - phase (-1, -1) x)
  have hp (n : ℤ × ℤ) : μ.Integrable (phase n) := by
    have hm : Continuous (phase n) := by unfold phase twoPointFourierPhase dot; fun_prop
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by simp [phase, twoPointFourierPhase, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I]
  have hD : μ.Integrable D := by
    have hm : Continuous D := by unfold D; fun_prop
    refine ((integrable_const (1 : ℝ)).add hMoment).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      simp only [D, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Pi.add_apply]
      exact (norm_snd_le x).trans (by nlinarith [sq_nonneg (‖x‖ - 1)])
  have hmesh : (∫ᵛ x, (mesh - D) x ∂[B; μ]) =
      ((finiteLocalValues c L V).grad w).2 - twoPointFourierFirstMomentTwo μ := by
    have hm : μ.Integrable mesh :=
      (((hp (0, 0)).sub (hp (0, -1))).add (hp (-1, 0)) |>.sub (hp (-1, -1)) |>.smul r)
    rw [VectorMeasure.integral_sub hm hD]
    change (∫ᵛ x, r • (phase (0, 0) - phase (0, -1) + phase (-1, 0) - phase (-1, -1)) x
      ∂[B; μ]) - (∫ᵛ x, D x ∂[B; μ]) = _
    rw [VectorMeasure.integral_fun_smul,
      VectorMeasure.integral_sub (((hp (0, 0)).sub (hp (0, -1))).add (hp (-1, 0))) (hp (-1, -1)),
      VectorMeasure.integral_add ((hp (0, 0)).sub (hp (0, -1))) (hp (-1, 0)),
      VectorMeasure.integral_sub (hp (0, 0)) (hp (0, -1))]
    simp only [finiteLocalValues]
    rw [hFourier (0, 0) (by simp), hFourier (0, -1) (by simp),
      hFourier (-1, 0) (by simp), hFourier (-1, -1) (by simp)]
    simp [B, phase, D, r, twoPointFourier, twoPointFourierFirstMomentTwo, Complex.real_smul]
  have hc : Continuous (mesh - D) := by
    change Continuous (fun x => mesh x - D x)
    unfold mesh D phase twoPointFourierPhase dot
    fun_prop
  rw [← hmesh]
  exact norm_fourierIntegral_le_of_secondMoment μ hMoment _ hc _ (norm_fourModeTwo_sub_linear_le hL)

/-- Convergence of the signed kinetic readout from the same first moment
and a uniform second absolute moment. No separate rate on the four
individual Fourier evaluations is required. -/
theorem finiteLocalValues_grad_two_tendsto_of_fourierMoments
    (c : ℝ) (V : (L : ℝ) → Alg (irDim c L)) (w : ℤˣ)
    (μ : ℝ → VectorMeasure (ℝ × ℝ) ℂ) (K : ℝ) (z : ℂ)
    (hFourier : ∀ᶠ L in atTop, ∀ n ∈
      ({(0, 0), (0, -1), (-1, 0), (-1, -1)} : Finset (ℤ × ℤ)),
      twoPointKernel c L (V L) n w = twoPointFourier (μ L) (adaptedMode L n))
    (hMass : ∀ᶠ L in atTop, IsFiniteMeasure (μ L).variation ∧
      Integrable (fun x : ℝ × ℝ => ‖x‖ ^ 2) (μ L).variation ∧
      (∫ x, ‖x‖ ^ 2 ∂(μ L).variation) ≤ K)
    (hLimit : Tendsto (fun L => twoPointFourierFirstMomentTwo (μ L)) atTop (𝓝 z)) :
    Tendsto (fun L => ((finiteLocalValues c L (V L)).grad w).2) atTop (𝓝 z) := by
  have hRate : Tendsto (fun L : ℝ => (6 * Real.pi / L) * K) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0)).const_mul
        (6 * Real.pi)).mul_const K
  have hDiff : Tendsto (fun L =>
      ((finiteLocalValues c L (V L)).grad w).2 - twoPointFourierFirstMomentTwo (μ L)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hRate
    filter_upwards [hFourier, hMass, eventually_gt_atTop (0 : ℝ)] with L hF hm hL
    let _ := hm.1
    exact (norm_finiteLocalValues_grad_two_sub_firstMoment_le_of_fourier c hL (V L) w
      (μ L) hm.2.1 hF).trans (mul_le_mul_of_nonneg_left hm.2.2 (by positivity))
  simpa only [sub_add_cancel, zero_add] using hDiff.add hLimit

end TiltedIsing.Impl.Reference.GMT20Parameters

