-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightTestedParseval
import Mathlib.Tactic

/-!
# B2': the lattice Fourier transform of a smooth compactly supported test is absolutely summable

For `ψ ∈ C_c^∞(ℝ²)` real valued, `ψ̌(x) = ∫ ψ(q) e^{-iq·x} dq` (`heightLatticeTransform`) is `ℓ¹(ℤ²)`:
`ψ̌(x) = 𝓕ψ(x/2π)` for Mathlib's Fourier transform, `𝓕ψ` is a Schwartz function
(`HasCompactSupport.toSchwartzMap`, `SchwartzMap.fourierTransformCLM`), hence decays like
`(1+‖w‖)^{-4}`, which is dominated on `ℤ²` by `((1+|x₀|)(1+|x₁|))^{-2}`.
-/

@[expose] public section

open MeasureTheory
open scoped FourierTransform SchwartzMap ContDiff

namespace TiltedIsing.Impl.Height

noncomputable section

local notation "Plane" => HeightTestPlane

/-- `ψ̌(x) = 𝓕ψ(x/2π)`, with `𝓕 f (w) = ∫ e^{-2πi⟪q,w⟫} f(q) dq`. -/
theorem heightLatticeTransform_eq_fourier (ψ : Plane → ℝ) (x : ℤ × ℤ) :
    heightLatticeTransform ψ x =
      𝓕 (fun q : Plane => (ψ q : ℂ))
        (WithLp.toLp 2 ![(x.1 : ℝ) / (2 * Real.pi), (x.2 : ℝ) / (2 * Real.pi)]) := by
  rw [Real.fourier_eq']
  unfold heightLatticeTransform
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  simp only [heightTestPhase, heightTestAngle, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
    PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 2
  push_cast
  field_simp
  ring

/-- `Σ_n (1+|n|)^{-2} < ∞` over `ℤ`. -/
theorem summable_inv_one_add_abs_sq :
    Summable fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  have h1 := (Real.summable_one_div_int_add_rpow 1 2).2 (by norm_num)
  have h2 := (Real.summable_one_div_int_add_rpow (-1) 2).2 (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h1.add h2)
  simp only [Real.rpow_two, one_div]
  rcases le_or_gt 0 n with hn | hn
  · have : (1 + |(n : ℝ)|) = |(n : ℝ) + 1| := by
      rw [abs_of_nonneg (by exact_mod_cast hn), abs_of_nonneg (by positivity)]; ring
    rw [this]
    have : 0 ≤ (|(n : ℝ) + -1| ^ 2)⁻¹ := by positivity
    linarith
  · have : (1 + |(n : ℝ)|) = |(n : ℝ) + -1| := by
      have : (n : ℝ) < 0 := by exact_mod_cast hn
      rw [abs_of_neg this, abs_of_neg (by linarith)]; ring
    rw [this]
    have : 0 ≤ (|(n : ℝ) + 1| ^ 2)⁻¹ := by positivity
    linarith

/-- Polynomial decay of the lattice Fourier transform of a smooth compactly supported test. -/
theorem norm_heightLatticeTransform_le {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℤ × ℤ,
      ‖heightLatticeTransform ψ x‖ ≤
        C * (((1 + |((x.1 : ℤ) : ℝ)|) * (1 + |((x.2 : ℤ) : ℝ)|)) ^ 2)⁻¹ := by
  set f : Plane → ℂ := fun q => (ψ q : ℂ) with hfdef
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp hψ
  have hfc : HasCompactSupport f := hc.comp_left Complex.ofReal_zero
  let S : 𝓢(Plane, ℂ) := hfc.toSchwartzMap hf
  let T : 𝓢(Plane, ℂ) := 𝓕 S
  have hT : ∀ w, (T : Plane → ℂ) w = 𝓕 f w := fun w => rfl
  obtain ⟨C0, hC0, h0⟩ := T.decay 0 0
  obtain ⟨C4, hC4, h4⟩ := T.decay 4 0
  have hdecay : ∀ w : Plane, (1 + ‖w‖) ^ 4 * ‖(T : Plane → ℂ) w‖ ≤ 8 * (C0 + C4) := by
    intro w
    have e0 := h0 w
    have e4 := h4 w
    rw [norm_iteratedFDeriv_zero] at e0 e4
    simp only [pow_zero, one_mul] at e0
    have ht : (1 + ‖w‖) ^ 4 ≤ 8 * (1 + ‖w‖ ^ 4) := by
      have := norm_nonneg w
      nlinarith [sq_nonneg (‖w‖ - 1), sq_nonneg (‖w‖ ^ 2 - 1), sq_nonneg (‖w‖ + 1),
        mul_nonneg this (sq_nonneg (‖w‖ - 1))]
    calc (1 + ‖w‖) ^ 4 * ‖(T : Plane → ℂ) w‖ ≤ 8 * (1 + ‖w‖ ^ 4) * ‖(T : Plane → ℂ) w‖ :=
          mul_le_mul_of_nonneg_right ht (norm_nonneg _)
      _ = 8 * (‖(T : Plane → ℂ) w‖ + ‖w‖ ^ 4 * ‖(T : Plane → ℂ) w‖) := by ring
      _ ≤ 8 * (C0 + C4) := by gcongr
  refine ⟨8 * (C0 + C4) * (2 * Real.pi) ^ 4, by positivity, fun x => ?_⟩
  rw [heightLatticeTransform_eq_fourier, ← hT]
  set w : Plane := WithLp.toLp 2 ![(x.1 : ℝ) / (2 * Real.pi), (x.2 : ℝ) / (2 * Real.pi)] with hw
  have hpi : 0 < 2 * Real.pi := by positivity
  set a : ℝ := 1 + |((x.1 : ℤ) : ℝ)| with ha
  set b : ℝ := 1 + |((x.2 : ℤ) : ℝ)| with hb
  have ha1 : 1 ≤ a := by rw [ha]; linarith [abs_nonneg ((x.1 : ℤ) : ℝ)]
  have hb1 : 1 ≤ b := by rw [hb]; linarith [abs_nonneg ((x.2 : ℤ) : ℝ)]
  have hw0 : |((x.1 : ℤ) : ℝ)| / (2 * Real.pi) ≤ ‖w‖ := by
    have := PiLp.norm_apply_le w 0
    simp only [hw, PiLp.toLp_apply, Matrix.cons_val_zero, Real.norm_eq_abs] at this
    rwa [abs_div, abs_of_pos hpi] at this
  have hw1 : |((x.2 : ℤ) : ℝ)| / (2 * Real.pi) ≤ ‖w‖ := by
    have := PiLp.norm_apply_le w 1
    have e : w 1 = ((x.2 : ℤ) : ℝ) / (2 * Real.pi) := by simp [hw]
    rwa [e, Real.norm_eq_abs, abs_div, abs_of_pos hpi] at this
  have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hA : a / (2 * Real.pi) ≤ 1 + ‖w‖ := by
    rw [div_le_iff₀ hpi]
    have : |((x.1 : ℤ) : ℝ)| ≤ ‖w‖ * (2 * Real.pi) := by
      rwa [div_le_iff₀ hpi] at hw0
    rw [ha]; nlinarith [norm_nonneg w]
  have hB : b / (2 * Real.pi) ≤ 1 + ‖w‖ := by
    rw [div_le_iff₀ hpi]
    have : |((x.2 : ℤ) : ℝ)| ≤ ‖w‖ * (2 * Real.pi) := by
      rwa [div_le_iff₀ hpi] at hw1
    rw [hb]; nlinarith [norm_nonneg w]
  have hab : (a * b) / (2 * Real.pi) ^ 2 ≤ (1 + ‖w‖) ^ 2 := by
    have := mul_le_mul hA hB (by positivity) (by positivity)
    calc (a * b) / (2 * Real.pi) ^ 2 = a / (2 * Real.pi) * (b / (2 * Real.pi)) := by
          field_simp
      _ ≤ (1 + ‖w‖) * (1 + ‖w‖) := this
      _ = (1 + ‖w‖) ^ 2 := by ring
  have hab4 : ((a * b) / (2 * Real.pi) ^ 2) ^ 2 ≤ (1 + ‖w‖) ^ 4 := by
    calc ((a * b) / (2 * Real.pi) ^ 2) ^ 2 ≤ ((1 + ‖w‖) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hab 2
      _ = (1 + ‖w‖) ^ 4 := by ring
  have hdw := hdecay w
  have hpos : 0 < ((a * b) ^ 2) := by positivity
  have hq : 0 < (1 + ‖w‖) ^ 4 := by positivity
  -- ‖T w‖ ≤ K / (1+‖w‖)^4 ≤ K (2π)^4 / (ab)^2
  have hTw : ‖(T : Plane → ℂ) w‖ ≤ 8 * (C0 + C4) / (1 + ‖w‖) ^ 4 := by
    rw [le_div_iff₀ hq]; linarith [hdw]
  calc ‖(T : Plane → ℂ) w‖ ≤ 8 * (C0 + C4) / (1 + ‖w‖) ^ 4 := hTw
    _ ≤ 8 * (C0 + C4) / (((a * b) / (2 * Real.pi) ^ 2) ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hab4
    _ = 8 * (C0 + C4) * (2 * Real.pi) ^ 4 * ((a * b) ^ 2)⁻¹ := by
        field_simp

/-- B2': `ψ̌ ∈ ℓ¹(ℤ²)` for `ψ ∈ C_c^∞`. -/
theorem summable_norm_heightLatticeTransform {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    Summable fun x : ℤ × ℤ => ‖heightLatticeTransform ψ x‖ := by
  obtain ⟨C, hC, hb⟩ := norm_heightLatticeTransform_le hψ hc
  have hs : Summable fun x : ℤ × ℤ =>
      C * (((1 + |((x.1 : ℤ) : ℝ)|) ^ 2)⁻¹ * ((1 + |((x.2 : ℤ) : ℝ)|) ^ 2)⁻¹) :=
    (Summable.mul_of_nonneg summable_inv_one_add_abs_sq summable_inv_one_add_abs_sq
      (fun n => by positivity) (fun n => by positivity)).mul_left C
  refine Summable.of_nonneg_of_le (fun x => norm_nonneg _) (fun x => ?_) hs
  refine (hb x).trans (le_of_eq ?_)
  rw [mul_pow, mul_inv]

end

end TiltedIsing.Impl.Height

