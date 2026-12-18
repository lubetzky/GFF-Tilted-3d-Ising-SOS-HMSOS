-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBubbleSmoothing
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopShellAlgebra
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopShellMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3BandSplit
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellMass
import Mathlib.Tactic

/-! # Second-moment gain for changing the real upper cutoff -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem nativeUVC3SpatialBand_norm_le_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 0 < L) (h M : ℕ) (ω : Bool) (x : ℝ × ℝ),
      1 ≤ L → h ≤ M → ‖x‖ ≤ L/2 → ‖nativeUVC3SpatialBand L hL h M ω x‖ ≤ C * (2 : ℝ)^M := by
  obtain ⟨C, a, hC, ha, H⟩ := nativeUVC3FiniteShell_decay 1 zero_lt_one
  refine ⟨2*C, by positivity, fun L hL h M ω x hL₁ hh hx => ?_⟩
  have hshell (k : ℕ) (hk : k ≤ M) : ‖nativeUVC3FiniteShellKernel L hL M k ω x‖ ≤ C*(2 : ℝ)^k := by
    have hk₁ : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
    have hstop : 1 ≤ L*(2 : ℝ)^k := by
      simpa using mul_le_mul hL₁ hk₁ zero_le_one hL.le
    have he : Real.exp (-a * Real.sqrt ((2 : ℝ)^k * ‖x‖)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Real.sqrt_nonneg _)
    exact (by
      simpa only [zpow_natCast] using (H L hL M k ω x (by exact_mod_cast hk)
        (by simpa only [zpow_natCast] using hstop) hx).trans
        (mul_le_of_le_one_right (by positivity) (by simpa only [zpow_natCast] using he)))
  have hsum (n : ℕ) (hn : n ≤ M) :
      ‖nativeUVC3SpatialBand L hL (M-n : ℕ) M ω x‖ ≤
        C * ((2 : ℝ)^(M+1) - (2 : ℝ)^((M-n)+1)) := by
    induction n with
    | zero =>
      simp [nativeUVC3SpatialBand, nativeUVC3BandMultiplier]
    | succ n ih =>
      let k := M-n
      have hk : k ≤ M := Nat.sub_le _ _
      have hk₀ : 0 < k := by dsimp [k]; omega
      have hs : ((M-(n+1) : ℕ) : ℤ) = (k : ℤ)-1 := by dsimp [k]; omega
      have hpow : (M-(n+1))+1 = k := by dsimp [k]; omega
      rw [hs, hpow, nativeUVC3SpatialBand_step]
      refine (norm_add_le _ _).trans (add_le_add (ih (by omega)) (hshell k hk) |>.trans ?_)
      change C*((2 : ℝ)^(M+1)-(2 : ℝ)^(k+1)) + C*(2 : ℝ)^k ≤ _
      rw [pow_succ (2 : ℝ) k]
      ring_nf
      exact le_rfl
  have hb := hsum (M-h) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hh] at hb
  have hlast : C * ((2 : ℝ)^(M+1) - (2 : ℝ)^(h+1)) ≤ 2*C*(2 : ℝ)^M := by
    rw [pow_succ (2 : ℝ) M]
    nlinarith only [mul_nonneg hC.le (show 0 ≤ (2 : ℝ)^(h+1) by positivity)]
  exact hb.trans hlast

private theorem twoMomentEnvelope_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ × ℝ => ‖x‖^2 * (1 + ‖x‖)^2 * Real.exp (-a * Real.sqrt ‖x‖)) := by
  rw [integrable_fun_norm_addHaar (volume : Measure (ℝ × ℝ))
    (f := fun t : ℝ => t^2 * (1+t)^2 * Real.exp (-a * Real.sqrt t))]
  have h (n : ℕ) : IntegrableOn
      (fun t : ℝ => t^n * Real.exp (-a * Real.sqrt t)) (Set.Ioi 0) := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (s := (n : ℝ))
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) (by norm_num) ha)
  refine ((h 3).add (((h 4).const_mul 2).add (h 5))).congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, Nat.reduceSub, pow_one, smul_eq_mul]
  ring

/-- At fixed upper index, changing the real part of the upper cutoff costs
an entire (4^{-M}) in the second spatial moment of the signed free bubble. -/
theorem nativeUVC3TopBubble_sub_unit_weightedMoment (ω : Bool) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧ ∀ (L : ℝ) (hL : 0 < L)
      (t : NativeUVC3TopDilation) (h M : ℕ) (κ : ℝ), 1 ≤ L → h ≤ M → κ ≤ κ₀ →
      (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2), referenceUV_bubbleWeight κ x *
        ‖nativeUVC3TopBubble L hL t h M ω x -
          nativeUVC3TopBubble L hL ⟨1, by norm_num⟩ h M ω x‖) ≤
        C * ((2 : ℝ)^M)⁻¹^2 := by
  obtain ⟨A, hA, H⟩ := nativeUVC3SpatialBand_norm_le_upper
  obtain ⟨B, a, hB, ha, J⟩ := nativeUVC3TopShell_decay ω
  let C₀ := (2*A+B)*B
  let G := fun x : ℝ × ℝ => ‖x‖^2 * (1 + ‖x‖)^2 * Real.exp (-(a/2)*Real.sqrt ‖x‖)
  let I := ∫ x, G x
  have hG : Integrable G := twoMomentEnvelope_integrable _ (by positivity)
  have hI : 0 ≤ I := integral_nonneg (fun _ => by dsimp [G]; positivity)
  refine ⟨a/4, C₀*(I+1), by positivity, by dsimp [C₀]; positivity,
    fun L hL t h M κ hL₁ hh hκ => ?_⟩
  let s : ℝ := (2 : ℝ)^M
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : 1 ≤ s := one_le_pow₀ (by norm_num)
  let U := nativeUVC3TopBubble L hL t h M ω
  let V := nativeUVC3TopBubble L hL ⟨1, by norm_num⟩ h M ω
  let E := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let f := fun x : ℝ × ℝ => referenceUV_bubbleWeight κ x * ‖U x - V x‖
  have hf : Continuous f := by
    apply Continuous.mul
    · unfold referenceUV_bubbleWeight
      fun_prop
    · exact ((nativeUVC3TopBubble_continuous L hL t h M ω).sub
        (nativeUVC3TopBubble_continuous L hL _ h M ω)).norm
  have hj : Integrable (fun x : ℝ × ℝ => C₀ * G (s • x)) :=
    (hG.comp_smul hs.ne').const_mul _
  have hdom (x : ℝ × ℝ) (hx : x ∈ E) : f x ≤ C₀ * G (s • x) := by
    have hx₀ : ‖x‖ ≤ L/2 := by simpa [E, dist_zero_right] using hx
    let X := nativeUVC3SpatialBand L hL h M ω
    let Y := nativeUVC3TopShellKernel L hL t M ω
    let e := Real.exp (-a * Real.sqrt (s*‖x‖))
    have he : e ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Real.sqrt_nonneg _))
    have hx₁ : ‖-x‖ ≤ L/2 := by simpa using hx₀
    have hX : ‖X x‖ ≤ A*s := H L hL h M ω x hL₁ hh hx₀
    have hX' : ‖X (-x)‖ ≤ A*s := H L hL h M ω (-x) hL₁ hh hx₁
    have hY : ‖Y x‖ ≤ B*s*e := J L hL t M x hL₁ hx₀
    have hY' : ‖Y (-x)‖ ≤ B*s*e := by simpa only [norm_neg, s, e, Y] using J L hL t M (-x) hL₁ hx₁
    have hYY : ‖Y (-x)‖ ≤ B*s := hY'.trans (mul_le_of_le_one_right (by positivity) he)
    have hdiff : U x - V x = -(Y x * X (-x) + X x * Y (-x) + Y x * Y (-x)) := by
      unfold U V nativeUVC3TopBubble
      simp_rw [nativeUVC3TopSpatialBand_one L hL (h : ℤ) M (by exact_mod_cast hh),
        nativeUVC3TopSpatialBand_eq_add L hL t (h : ℤ) M (by exact_mod_cast hh)]
      change -((X x + Y x) * (X (-x) + Y (-x))) - -(X x * X (-x)) = _
      ring
    have hBnd : ‖U x - V x‖ ≤ C₀*s^2*e := by
      rw [hdiff, norm_neg]
      refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _) |>.trans ?_)
      simp only [norm_mul]
      calc
        _ ≤ (B*s*e)*(A*s) + (A*s)*(B*s*e) + (B*s*e)*(B*s) :=
          add_le_add (add_le_add (mul_le_mul hY hX' (norm_nonneg _) (by positivity))
            (mul_le_mul hX hY' (norm_nonneg _) (by positivity)))
              (mul_le_mul hY hYY (norm_nonneg _) (by positivity))
        _ = _ := by dsimp [C₀]; ring
    have hgrow : ‖x‖ ≤ s*‖x‖ := le_mul_of_one_le_left (norm_nonneg x) hs₁
    have hexp : 2*κ*Real.sqrt ‖x‖ ≤ (a/2)*Real.sqrt (s*‖x‖) :=
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgrow) (by positivity))
    calc
      f x ≤ (‖x‖^2 * ((1+s*‖x‖)^2*Real.exp ((a/2)*Real.sqrt (s*‖x‖)))) * (C₀*s^2*e) := by
        unfold f referenceUV_bubbleWeight
        gcongr
      _ = _ := by
        unfold G e
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, ← mul_assoc]
        rw [show -(a/2)*Real.sqrt (s*‖x‖) =
          (a/2)*Real.sqrt (s*‖x‖) + (-a)*Real.sqrt (s*‖x‖) by ring, Real.exp_add]
        ring
  calc
    (∫ x in E, f x) ≤ ∫ x in E, C₀ * G (s • x) :=
      setIntegral_mono_on (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        hj.integrableOn measurableSet_closedBall hdom
    _ ≤ ∫ x, C₀ * G (s • x) :=
      setIntegral_le_integral hj (Filter.Eventually.of_forall fun _ => by dsimp [C₀, G]; positivity)
    _ = C₀ * I * s⁻¹^2 := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le),
        show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      dsimp [I]
      rw [inv_pow]
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right (by dsimp [C₀]; nlinarith only [mul_nonneg hA.le hB.le, sq_nonneg B])
        (by positivity)

/-- The Gaussian-smoothed effect of the real upper cutoff on the signed
free bubble is bounded by `C · 4⁻ᴹ`, uniformly for the prescribed compact
family of widths and for all periods at least one. -/
theorem nativeUVC3TopBubble_sub_unit_smoothed_le (K : Set ℝ) (hK : IsCompact K)
    (hpos : K ⊆ Set.Ioi 0) (ω : Bool) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ (w : ℝ) (hw : w ∈ K)
      (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
      (t : NativeUVC3TopDilation) (h M : ℕ), 1 ≤ L → h ≤ M →
      let V := nativeUVTorusPotential L w hL (hpos hw)
      let B := nativeUVC3TopBubble L hL t h M ω - nativeUVC3TopBubble L hL ⟨1, by norm_num⟩ h M ω
      (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z * ‖referenceUV_smoothBubble L V B z‖ₑ) ≤
        ENNReal.ofReal (C * ((2 : ℝ)^M)⁻¹^2) := by
  obtain ⟨κ, C, hκ, hC, H⟩ := nativeUVC3TopBubble_sub_unit_weightedMoment ω
  obtain ⟨D, hD, J⟩ := nativeUVC3TopBubbleDifference_smoothing_le K hK hpos κ hκ.le
  refine ⟨κ, (D+1)*C, hκ, by positivity, fun w hw L _ hL t h M hL₁ hh => ?_⟩
  intro V B
  refine (J w hw L hL hL₁ ⟨1, by norm_num⟩ t h M M ω).trans ?_
  have hb : (∫ x in Metric.closedBall (0 : ℝ × ℝ) (L/2), referenceUV_bubbleWeight κ x * ‖B x‖) ≤
      C * ((2 : ℝ)^M)⁻¹^2 := H L hL t h M κ hL₁ hh le_rfl
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ D+1)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal hb)

end TiltedIsing.Impl.Reference
