-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedLocal
import all TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import TiltedIsing.Impl.Reference.GMT17NativeFiniteChecks
import Mathlib.Tactic

/-! # Well-defined line integrals in the printed real flow -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory Filter Set Topology

/-- Equations (6.40), (6.43)–(6.45), pp. 52–53, force a positive
normalization divisor for the real printed ratios. Every cutoff
value between zero and one is active in the transition shell. -/
theorem dressingDefined_pos_of_divisor_ne_zero {j : ℕ} {z : ℝ}
    (h : dressingDefined j z) (hz : 1 + z ≠ 0) : 0 < 1 + z := by
  by_contra! hn
  have hneg : z < -1 := by
    have hlt := lt_of_le_of_ne hn hz
    linarith
  let r : ℝ := 1 / (-z)
  have hd : 0 < -z := by linarith
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := (div_lt_iff₀ hd).2 (by linarith)
  let f (t : ℝ) := cutoffLift j (t, 0)
  have hc : Continuous f := (cutoffLift_gevrey j).1.continuous.comp (continuous_id.prodMk continuous_const)
  have h0 : f 0 = 1 := cutoffLift_one_of_norm_le j (p := (0, 0)) (by
    simp [TiltedIsing.Impl.RG.momentumNorm]
    positivity)
  have hπ : f Real.pi = 0 := cutoffLift_zero_of_axis j
    (Or.inl (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]))
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' Real.pi_pos.le hc.continuousOn
    (show r ∈ Icc (f Real.pi) (f 0) from by rw [hπ, h0]; exact ⟨hr0.le, hr1.le⟩)
  have hπ' : Real.pi < 7 * Real.pi / 6 := by linarith [Real.pi_pos]
  have ht' : |t| ≤ Real.pi := by simpa [abs_of_nonneg ht.1] using ht.2
  have hnest := cutoff_mul_succ j (p := (t, 0)) ht' (by simp [Real.pi_pos.le])
  rw [cutoff_eq_cutoffLift _ (ht'.trans_lt hπ') (by simpa using hπ'.trans' Real.pi_pos),
    cutoff_eq_cutoffLift _ (ht'.trans_lt hπ') (by simpa using hπ'.trans' Real.pi_pos)] at hnest
  change cutoffLift j (t, 0) = r at he
  rw [he] at hnest
  have hnext : cutoffLift (j + 1) (t, 0) = 0 := by
    have hh : (r - 1) * cutoffLift (j + 1) (t, 0) = 0 := by linarith
    exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hr1.ne)
  have hf : shellLift j (t, 0) ≠ 0 := by
    rw [shellLift, he, hnext, sub_zero]
    exact hr0.ne'
  apply h (t, 0) hf
  rw [he]
  dsimp [r]
  rw [← mul_div_assoc, mul_one, div_neg, div_self (by linarith : z ≠ 0), add_neg_cancel]

/-- The multiplier denominators of (6.43)–(6.45), pp. 52–53, are
separated from zero for a fixed real ratio in its dressing domain. -/
theorem dressedDenominator_pos_of_positive_divisor {j : ℕ} {z : ℝ} (hz : 0 < 1 + z) (p : Momentum) :
    0 < 1 + z * cutoffLift j p := by
  obtain ⟨h0, h1⟩ := cutoffLift_range j p
  by_cases hp : 0 ≤ z
  · linarith [mul_nonneg hp h0]
  · linarith [mul_le_mul_of_nonpos_left h1 (le_of_not_ge hp)]

/-- The printed domain suffices for the Bochner integral in (6.43),
p. 53, after passing to the real mass-independent flow. -/
theorem dressedLine_integrable_of_dressingDefined {j : ℕ} {z : ℝ}
    (h : dressingDefined j z) (hz : 1 + z ≠ 0) (c : Fin 4) (x : Position) :
    Integrable (fun p : Momentum => positionCharacter (-p) x * covarianceLift j (z : ℂ) c p) := by
  have hpos := dressingDefined_pos_of_divisor_ne_zero h hz
  have hc : Continuous (covarianceLift j (z : ℂ) c) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hzero : p = 0
    · subst p
      exact continuousAt_const.congr (covarianceLift_eventually_zero_at_origin j z c).symm
    by_cases hb : |p.1| < Real.pi ∧ |p.2| < Real.pi
    · have hD := sine_denominator_ne hb.1 hb.2 hzero c
      have hd : 1 + (z : ℂ) * (cutoffLift j p : ℂ) ≠ 0 := by
        exact_mod_cast (dressedDenominator_pos_of_positive_divisor (j := j) hpos p).ne'
      have hχ (k : ℕ) : Continuous (fun q => (cutoffLift k q : ℂ)) :=
        Complex.ofRealCLM.continuous.comp (cutoffLift_gevrey k).1.continuous
      have hf : Continuous (fun q => (shellLift j q : ℂ)) := by
        have he : (fun q => (shellLift j q : ℂ)) =
            (fun q => (cutoffLift j q : ℂ)) - fun q => (cutoffLift (j + 1) q : ℂ) := by
          funext q
          simp [shellLift]
        rw [he]
        exact (hχ j).sub (hχ (j + 1))
      have hA : Continuous (fun q => 1 + (z : ℂ) * (cutoffLift j q : ℂ)) :=
        continuous_const.add (continuous_const.mul (hχ j))
      have hB : Continuous (fun q => 2 * GMT17NativeShell.dirac (plusChirality c)
          (GMT17NativeShell.sineMomentum q)) := by
        let w : ℂ := if plusChirality c then 1 else -1
        have he : (fun q => 2 * GMT17NativeShell.dirac (plusChirality c)
            (GMT17NativeShell.sineMomentum q)) =
            fun q : Momentum => 2 * (-Complex.I * (Real.sin q.1 : ℂ) + w * (Real.sin q.2 : ℂ)) := by
          funext q
          cases hg : plusChirality c <;> apply Complex.ext <;>
            simp [GMT17NativeShell.dirac, GMT17NativeShell.sineMomentum, w, hg,
              Complex.mul_re, Complex.mul_im, -Complex.ofReal_sin]
        rw [he]
        fun_prop
      exact ((hf.continuousAt.mul continuousAt_const).div hA.continuousAt hd).div
        hB.continuousAt hD
    · have hp : 2 * Real.pi / 3 < |p.1| ∨ 2 * Real.pi / 3 < |p.2| := by
        push Not at hb
        by_cases ht : |p.1| < Real.pi
        · right
          linarith [hb ht, Real.pi_pos]
        · left
          linarith [le_of_not_gt ht, Real.pi_pos]
      apply (continuousAt_const : ContinuousAt (fun _ : Momentum => (0 : ℂ)) p).congr
      rcases hp with hp | hp
      · filter_upwards [(isOpen_lt continuous_const continuous_fst.abs).mem_nhds hp] with q hq
        exact (covarianceLift_zero_of_axis j z c (Or.inl hq.le)).symm
      · filter_upwards [(isOpen_lt continuous_const continuous_snd.abs).mem_nhds hp] with q hq
        exact (covarianceLift_zero_of_axis j z c (Or.inr hq.le)).symm
  exact ((continuous_inverseCharacter x).mul hc).integrable_of_hasCompactSupport
    (covarianceLift_hasCompactSupport j z c).mul_left

/-- The recursion (Z_{-j-1}=Z_{-j}(1+z_{-j})) of (6.40), p. 52,
gives nonzero normalizations along a prefix of defined divisors. -/
theorem fieldNormalization_ne_zero_of_divisors {z : ℕ → ℝ} {j : ℕ}
    (h : ∀ k < j, 1 + z k ≠ 0) : fieldNormalization z j ≠ 0 := by
  induction j with
  | zero => exact one_ne_zero
  | succ j ih =>
    rw [fieldNormalization]
    exact mul_ne_zero (ih (fun k hk => h k (hk.trans_le (Nat.le_succ j)))) (h j (Nat.lt_succ_self j))

/-- The even-degree factor in (6.46), p. 53, is exactly the corresponding
power of the incoming-to-outgoing normalization quotient. -/
theorem rescaleEven_eq_fieldNormalization_of_divisors {z : ℕ → ℝ} {j : ℕ}
    (h : ∀ k < j + 1, 1 + z k ≠ 0) (d : ℕ) :
    rescaleEven (z j) d =
      (((fieldNormalization z j / fieldNormalization z (j + 1) : ℝ) : ℂ) ^ (d + 1)) := by
  have hZ := fieldNormalization_ne_zero_of_divisors
    (fun k hk => h k (hk.trans_le (Nat.le_succ j)))
  have hR : fieldNormalization z (j + 1) / fieldNormalization z j = 1 + z j := by
    rw [fieldNormalization]
    field_simp
  rw [rescaleEven, ← hR, ← inv_pow, Complex.ofReal_div, inv_div, Complex.ofReal_div]

end TiltedIsing.Impl.Reference.GMT17Printed
