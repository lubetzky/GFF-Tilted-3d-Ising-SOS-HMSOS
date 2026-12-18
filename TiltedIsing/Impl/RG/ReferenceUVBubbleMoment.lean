-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVShellMass
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Weighted second moment of the continuum UV bubble

In a telescoping difference of bubbles at consecutive
upper cutoffs, one covariance is on the new shell. The lower shells
can be summed using their sup norms. Two spatial powers are then
enough to give an upper-cutoff summable bound even on the diagonal.
-/

public section
open MeasureTheory Set
namespace TiltedIsing.Impl.RG

/-- The spatial covariance of (n) shells above (h), evaluated with
a common ambient Fourier cutoff (M). -/
@[expose] noncomputable def referenceUV_spatialBand (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool) (x : ℝ × ℝ) : ℂ :=
  ∑ j ∈ Finset.range n, referenceDensityFiniteTorusShellKernel L hL M
    (h + 1 + (j : ℤ)) ω x

/-- The bare connected two-source spatial bubble of the band. -/
@[expose] noncomputable def referenceUV_spatialBubble (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool) (x : ℝ × ℝ) : ℂ :=
  -(referenceUV_spatialBand L hL M h n ω x *
    referenceUV_spatialBand L hL M h n ω (-x))

/-- The two-moment spatial weight on the central square. -/
@[expose] noncomputable def referenceUV_bubbleWeight (κ : ℝ) (x : ℝ × ℝ) : ℝ :=
  ‖x‖ ^ 2 * ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖))

private theorem referenceUV_bubbleEnvelope_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ × ℝ => ‖x‖ ^ 2 * (1 + ‖x‖)^2 * Real.exp (-a * Real.sqrt ‖x‖)) := by
  rw [integrable_fun_norm_addHaar (volume : Measure (ℝ × ℝ))
    (f := fun t : ℝ => t ^ 2 * (1 + t)^2 * Real.exp (-a * Real.sqrt t))]
  have hint (n : ℕ) : IntegrableOn
      (fun t : ℝ => t ^ n * Real.exp (-a * Real.sqrt t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (s := (n : ℝ))
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _)) (by norm_num) ha)
  have hsum := (hint 3).add (((hint 4).const_mul 2).add (hint 5))
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, hdim, Nat.reduceSub, pow_one, smul_eq_mul]
  ring

/-- An individual increment of the UV bubble has second weighted
moment (O(2^{-2j})), for (j=h+1+n), uniformly in the ambient cutoff. -/
theorem referenceUV_spatialBubble_increment_weightedMoment (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool) (κ : ℝ),
        0 ≤ h → h + 1 + (n : ℤ) ≤ M → cstar ≤ L * (2 : ℝ)^h → κ ≤ κ₀ →
        (∫ x : ℝ × ℝ in Metric.closedBall 0 (L / 2),
          referenceUV_bubbleWeight κ x *
            ‖referenceUV_spatialBubble L hL M h (n+1) ω x -
              referenceUV_spatialBubble L hL M h n ω x‖) ≤
          C * ((2 : ℝ) ^ (h + 1 + (n : ℤ)))⁻¹ ^ 2 := by
  obtain ⟨A, a, hA, ha, hd⟩ := referenceUV_finiteShell_decay cstar hcstar
  let G := fun x : ℝ × ℝ => ‖x‖ ^ 2 * (1 + ‖x‖)^2 * Real.exp (-(a/2) * Real.sqrt ‖x‖)
  have hG : Integrable G := referenceUV_bubbleEnvelope_integrable (a/2) (by positivity)
  let I := ∫ x, G x
  have hI : 0 ≤ I := integral_nonneg (fun _ => by dsimp [G]; positivity)
  refine ⟨a/4, 3*A^2*(I+1), by positivity, by positivity, ?_⟩
  intro L hL M h n ω κ hh hM hstop hκ
  let j : ℤ := h + 1 + (n : ℤ)
  let s : ℝ := (2 : ℝ)^j
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : 1 ≤ s := one_le_zpow₀ (by norm_num) (by dsimp [j]; omega)
  let B := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let H := referenceUV_spatialBand L hL M h n ω
  let g := referenceDensityFiniteTorusShellKernel L hL M j ω
  have hshell (k : ℤ) (hk : h ≤ k) (hkM : k ≤ M) (x : ℝ × ℝ) (hx : x ∈ B) :=
    hd L hL M k ω x hkM
      (hstop.trans (mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (by norm_num) hk) hL.le))
      (by simpa [B, dist_zero_right] using hx)
  have hdyadic (m : ℕ) :
      (∑ k ∈ Finset.range m, (2 : ℝ) ^ (h + 1 + (k : ℤ))) ≤
        (2 : ℝ) ^ (h + 1 + (m : ℤ)) := by
    induction m with
    | zero => simp; positivity
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) (h + 1 + (m : ℤ)) 1, zpow_one]
      linarith only [ih]
  have hH (x : ℝ × ℝ) (hx : x ∈ B) : ‖H x‖ ≤ A*s := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range n, A * (2 : ℝ) ^ (h + 1 + (k : ℤ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' : k < n := Finset.mem_range.mp hk
        refine (hshell _ (by omega) (by omega) x hx).trans ?_
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (by positivity)))
      _ ≤ A*s := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hdyadic n) hA.le
  have hdiff (x : ℝ × ℝ) (hx : x ∈ B) :
      ‖referenceUV_spatialBubble L hL M h (n+1) ω x -
        referenceUV_spatialBubble L hL M h n ω x‖ ≤
        3 * A^2 * s^2 * Real.exp (-a * Real.sqrt (s * ‖x‖)) := by
    have hx' : -x ∈ B := by simpa [B, dist_zero_right] using hx
    let e := Real.exp (-a * Real.sqrt (s*‖x‖))
    have he : e ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (by positivity))
    have hg₁ : ‖g x‖ ≤ A*s*e := hshell j (by dsimp [j]; omega) hM x hx
    have hg₂ : ‖g (-x)‖ ≤ A*s*e := by
      simpa only [norm_neg] using hshell j (by dsimp [j]; omega) hM (-x) hx'
    have hg₂' : ‖g (-x)‖ ≤ A*s := hg₂.trans (mul_le_of_le_one_right (by positivity) he)
    have heq : referenceUV_spatialBubble L hL M h (n+1) ω x -
        referenceUV_spatialBubble L hL M h n ω x =
        -(H x * g (-x) + g x * H (-x) + g x * g (-x)) := by
      simp only [referenceUV_spatialBubble, referenceUV_spatialBand, Finset.sum_range_succ,
        H, g, j]
      ring
    rw [heq, norm_neg]
    calc
      _ ≤ ‖H x‖ * ‖g (-x)‖ + ‖g x‖ * ‖H (-x)‖ + ‖g x‖ * ‖g (-x)‖ := by
        refine (norm_add_le _ _).trans ?_
        simpa only [norm_mul] using add_le_add
          (norm_add_le (H x * g (-x)) (g x * H (-x))) (le_rfl : ‖g x * g (-x)‖ ≤ _)
      _ ≤ A*s*(A*s*e) + (A*s*e)*(A*s) + (A*s*e)*(A*s) := by
        gcongr
        · exact hH x hx
        · exact hH (-x) hx'
      _ = _ := by dsimp [e]; ring
  let F := fun x => referenceUV_bubbleWeight κ x *
    ‖referenceUV_spatialBubble L hL M h (n+1) ω x -
      referenceUV_spatialBubble L hL M h n ω x‖
  have hFc : Continuous F := by
    unfold F referenceUV_bubbleWeight referenceUV_spatialBubble referenceUV_spatialBand
      referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hF : IntegrableOn F B := hFc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hmajor := (hG.comp_smul hs.ne').const_mul (3*A^2)
  have hdom (x : ℝ × ℝ) (hx : x ∈ B) : F x ≤ (3*A^2) * G (s • x) := by
    have hscale : ‖x‖ ≤ s*‖x‖ := le_mul_of_one_le_left (norm_nonneg _) hs₁
    have hexp : 2 * κ * Real.sqrt ‖x‖ ≤ (a/2) * Real.sqrt (s*‖x‖) := by
      calc
        _ ≤ (a/2) * Real.sqrt ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hscale) (by positivity)
    calc
      F x ≤ ‖x‖^2 * ((1 + s*‖x‖)^2 * Real.exp ((a/2)*Real.sqrt (s*‖x‖))) *
          (3*A^2*s^2 * Real.exp (-a*Real.sqrt (s*‖x‖))) := by
        unfold F referenceUV_bubbleWeight
        gcongr
        exact hdiff x hx
      _ = _ := by
        unfold G
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs,
          show -(a/2) * Real.sqrt (s*‖x‖) =
            (a/2)*Real.sqrt (s*‖x‖) + -a*Real.sqrt (s*‖x‖) by ring, Real.exp_add]
        ring
  change (∫ x in B, F x) ≤ _
  calc
    _ ≤ ∫ x in B, (3*A^2)*G (s • x) :=
      setIntegral_mono_on hF hmajor.integrableOn measurableSet_closedBall hdom
    _ ≤ ∫ x, (3*A^2)*G (s • x) :=
      setIntegral_le_integral hmajor (Filter.Eventually.of_forall fun _ => by dsimp [G]; positivity)
    _ = (3*A^2*I) * s⁻¹^2 := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le),
        show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul, ← inv_pow]
      change (3*A^2)*(s⁻¹^2 * I) = _
      ring
    _ ≤ _ := by
      gcongr
      linarith

/-- The two-moment norm of a bubble cutoff difference is bounded by
the scale of the smaller upper cutoff, (h+n). Taking (n=0)
also gives the full bubble bound at lower cutoff (h). -/
theorem referenceUV_spatialBubble_difference_weightedMoment (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ) (ω : Bool) (κ : ℝ),
        0 ≤ h → h + ((n+p : ℕ) : ℤ) ≤ M → cstar ≤ L * (2 : ℝ)^h → κ ≤ κ₀ →
        (∫ x : ℝ × ℝ in Metric.closedBall 0 (L / 2),
          referenceUV_bubbleWeight κ x *
            ‖referenceUV_spatialBubble L hL M h (n+p) ω x -
              referenceUV_spatialBubble L hL M h n ω x‖) ≤
          C * ((2 : ℝ) ^ (h + (n : ℤ)))⁻¹ ^ 2 := by
  obtain ⟨κ₀, C, hκ₀, hC, hinc⟩ := referenceUV_spatialBubble_increment_weightedMoment cstar hcstar
  refine ⟨κ₀, C / 3, hκ₀, by positivity, ?_⟩
  intro L hL M h n p ω κ hh hM hstop hκ
  let B := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let F := fun k => referenceUV_spatialBubble L hL M h k ω
  let Q := fun k j => ∫ x in B, referenceUV_bubbleWeight κ x * ‖F k x - F j x‖
  have hQi (k j : ℕ) : IntegrableOn
      (fun x => referenceUV_bubbleWeight κ x * ‖F k x - F j x‖) B := by
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
    apply Continuous.continuousOn
    unfold F referenceUV_bubbleWeight referenceUV_spatialBubble referenceUV_spatialBand
      referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have htri (k j l : ℕ) : Q k l ≤ Q k j + Q j l := by
    unfold Q
    rw [← integral_add (hQi k j) (hQi j l)]
    apply setIntegral_mono_on (hQi k l) ((hQi k j).add (hQi j l)) measurableSet_closedBall
    intro x _
    rw [Pi.add_apply, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by unfold referenceUV_bubbleWeight; positivity)
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  let s : ℝ := (2 : ℝ) ^ (h + (n : ℤ))
  have htel (j : ℕ) (hj : j ≤ p) :
      Q (n+j) n ≤ (C/3) * s⁻¹^2 * (1 - (1/4 : ℝ)^j) := by
    induction j with
    | zero => simp [Q]
    | succ j ih =>
      have hstep := hinc L hL M h (n+j) ω κ hh (by push_cast at *; omega) hstop hκ
      have hexp : h + 1 + ((n+j : ℕ) : ℤ) = h + (n : ℤ) + ((j + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hexp, zpow_add₀ (by norm_num), zpow_natCast, mul_inv, mul_pow, ← inv_pow,
        ← pow_mul, Nat.mul_comm, pow_mul, show (2 : ℝ)⁻¹ ^ 2 = 1/4 by norm_num] at hstep
      change Q (n+j+1) n ≤ _
      calc
        _ ≤ Q (n+j+1) (n+j) + Q (n+j) n := htri _ _ _
        _ ≤ C * (s⁻¹^2 * (1/4 : ℝ)^(j+1)) +
              (C/3)*s⁻¹^2*(1-(1/4 : ℝ)^j) := add_le_add hstep (ih (by omega))
        _ = _ := by rw [pow_succ]; ring
  change Q (n+p) n ≤ _
  refine (htel p le_rfl).trans ?_
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

end TiltedIsing.Impl.RG
