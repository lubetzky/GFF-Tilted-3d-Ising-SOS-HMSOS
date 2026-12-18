-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardUVKineticOrder
import TiltedIsing.Impl.Reference.NativeUVInputC3Radius
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import Mathlib.Tactic

/-! # Transport of the signed kinetic test at fixed antiperiodic labels -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- Simultaneous dilation of the period and the displacement preserves the
signed two-point test at each integer antiperiodic label. -/
theorem finiteWindow_quadraticTest_map_smul (L s : ℝ) (hL : 0 < L) (hs : 0 < s)
    (n : ℤ × ℤ) (β : Fin 2 → Bool × Bool)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    packet7C3UVQuadraticTest (adaptedMode (s*L) n) β (μ.map (fun x => s • x)) =
      packet7C3UVQuadraticTest (adaptedMode L n) β μ := by
  let e (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := s • x
  let sep (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
  let E (x : ℝ × ℝ) := s • x
  let m := adaptedMode (s*L) n
  have he : Measurable e := measurable_const_smul _
  have hE : Measurable E := measurable_const_smul _
  have hd : Measurable sep := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hsep : sep ∘ e = E ∘ sep := by
    funext x
    exact (smul_sub s _ _).symm
  have hmap : (μ.map e).map sep = (μ.map sep).map E := by
    rw [vmap_map _ he hd, vmap_map _ hd hE, hsep]
  have hq : adaptedMode L n = s • m := nativeUVC3_adaptedMode_dilate s L hs hL n
  have hp (q : ℝ × ℝ) :
      twoPointFourier ((μ.map sep).map E) q = twoPointFourier (μ.map sep) (s • q) := by
    let f := twoPointFourierPhase q
    have hf : Continuous f := by unfold f twoPointFourierPhase dot; fun_prop
    have hi : (μ.map sep).Integrable (f ∘ E) :=
      Integrable.of_bound (hf.measurable.comp hE).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by
          simp [f, twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
    have hphase : f ∘ E = twoPointFourierPhase (s • q) := by
      funext x
      change Complex.exp (Complex.I * (dot q (s • x) : ℂ)) =
        Complex.exp (Complex.I * (dot (s • q) x : ℂ))
      apply congrArg (fun z : ℝ => Complex.exp (Complex.I * (z : ℂ)))
      simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    unfold twoPointFourier
    rw [VectorMeasure.integral_map hE hf.aestronglyMeasurable hi]
    exact congrArg (fun F => ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map sep]) hphase
  unfold packet7C3UVQuadraticTest
  change (if _ then twoPointFourier ((μ.map e).map sep) m else
    if _ then -twoPointFourier ((μ.map e).map sep) (-m) else 0) = _
  simp only [hmap, hp, hq, smul_neg, sep]

/-- At positive coupling order the pinned Haar, Gaussian and covariance
factors give the signed quadratic normalization. The squared discriminant
root appears once for each coupling insertion. -/
theorem finiteWindow_quadraticDilationFactor_eq (s z : ℝ) (hs : s ≠ 0) (hz : z ≠ 0)
    (r : ℕ) (hr : 0 < r) :
    (-(s / z)) ^ ((4*r-2)/2) * ((s ^ 2) ^ r * (s⁻¹ ^ 2) ^ (2*r-1)) =
      -(s*z) / (z ^ 2) ^ r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hpair : (4 * n.succ - 2) / 2 = n*2+1 := by omega
  have hvol : 2 * n.succ - 1 = n*2+1 := by omega
  let a : ℝ := -(s / z)
  let b : ℝ := s^2
  let d : ℝ := s⁻¹ ^ 2
  have h0 : a * b * d = -(s*z) / z^2 := by
    dsimp [a, b, d]
    field_simp [hs, hz]
  have h1 : a^2 * b * d^2 = (z^2)⁻¹ := by
    dsimp [a, b, d]
    field_simp [hs, hz]
  change a ^ ((4*n.succ-2)/2) * (b ^ n.succ * d ^ (2*n.succ-1)) = _
  rw [hpair, hvol, pow_succ a, pow_mul a, pow_succ b, pow_succ d, pow_mul d]
  calc
    _ = (a * b * d) * ((a^2)^n * b^n * (d^2)^n) := by ring
    _ = (a * b * d) * (a^2 * b * d^2)^n := by rw [mul_pow, mul_pow]
    _ = -(s*z) / (z^2)^n.succ := by
      rw [h0, h1, inv_pow, pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring_nf
      rw [show n.succ * 2 = n*2+2 by omega, pow_add]
      ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
