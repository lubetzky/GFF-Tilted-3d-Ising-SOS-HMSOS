-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVSpatialShellUnitDecay
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-!
# Weighted planar mass of the real-offset Gaussian shell

Target (R2 spatial weighted-integral clause): uniformly in `j`, the real
fractional offset `θ ∈ [0,1]`, and chirality, the shell kernel has weighted
planar L¹ mass at most `C 2^{-j}`. The weight reserves exponential decay for
the two-point spatial norm used by the UV endpoint.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters
open TiltedIsing.Impl.RG MeasureTheory Set
open scoped ContDiff FourierTransform Topology

private theorem packet8GaussianUVPlanarWeight_integrable (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ × ℝ => (1 + ‖x‖)^2 * Real.exp (-a * Real.sqrt ‖x‖)) := by
  rw [integrable_fun_norm_addHaar (volume : Measure (ℝ × ℝ))
    (f := fun t : ℝ => (1 + t)^2 * Real.exp (-a * Real.sqrt t))]
  have hint (n : ℕ) : IntegrableOn
      (fun t : ℝ => t ^ n * Real.exp (-a * Real.sqrt t)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (s := (n : ℝ))
        (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _))
        (by norm_num) ha)
  have hsum := (hint 1).add (((hint 2).const_mul 2).add (hint 3))
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, hdim, Nat.reduceSub, pow_one, smul_eq_mul]
  ring

private theorem packet8GaussianPartialShellKernel_continuous
    (D : AdaptedInfraredCutoffData) (j : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (chirality : Bool) :
    Continuous (shellInverseFourierInterpolation
      (packet8GaussianPartialShellMultiplier D j θ chirality)) := by
  have hzero := packet8GaussianPartialShellMultiplier_zero_offset_jets D
  obtain ⟨A, B, hA, hB, hunit⟩ := hzero
  have hbase : ContDiff ℝ ∞ (packet8GaussianPartialShellMultiplier D 0 θ chirality) :=
    (hunit θ hθ₀ hθ₁ chirality).1
  let t : ℝ := Real.rpow 2 (-(j : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  let dilation : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := t • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hcomp : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      packet8GaussianPartialShellMultiplier D 0 θ chirality (dilation p)) :=
    hbase.comp dilation.contDiff
  have hscaled : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      (t : ℂ) * packet8GaussianPartialShellMultiplier D 0 θ chirality (dilation p)) :=
    contDiff_const.mul hcomp
  have heq : (fun p : ℝ × ℝ =>
      (t : ℂ) * packet8GaussianPartialShellMultiplier D 0 θ chirality (dilation p)) =
      packet8GaussianPartialShellMultiplier D j θ chirality := by
    funext p
    simpa [t, dilation] using
      (packet8GaussianPartialShellMultiplier_eq_rescaled D j θ chirality p).symm
  have hsmooth : ContDiff ℝ ∞
      (packet8GaussianPartialShellMultiplier D j θ chirality) := heq ▸ hscaled
  have hcompact : HasCompactSupport
      (packet8GaussianPartialShellMultiplier D j θ chirality) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ × ℝ)
        (4 * Real.rpow 2 (j : ℝ)))
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hnorm
    have hcut : packet8GaussianPartialShellCutoff D j θ p ≠ 0 := by
      intro hz
      apply hp
      simp [packet8GaussianPartialShellMultiplier, hz]
    have hsupp := packet8GaussianPartialShellCutoff_support D j hθ₀ hθ₁ p hcut
    have hscale : 0 < Real.rpow 2 (-(j : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hts : Real.rpow 2 (-(j : ℝ)) * Real.rpow 2 (j : ℝ) = 1 := by
      have h := Real.rpow_add (by norm_num : (0 : ℝ) < 2)
        (-(j : ℝ)) (j : ℝ)
      rw [show -(j : ℝ) + (j : ℝ) = 0 by ring, Real.rpow_zero] at h
      exact h.symm
    have hgt : 4 < Real.rpow 2 (-(j : ℝ)) * momentumNorm p := by
      have h₁ := mul_lt_mul_of_pos_left hnorm hscale
      have h₂ := mul_le_mul_of_nonneg_left (momentumProductNorm_le p) hscale.le
      nlinarith
    exact (not_lt_of_ge (le_of_lt hsupp.2)) hgt
  exact TiltedIsing.Impl.Reference.continuous_shellInverseFourierInterpolation
    hsmooth.continuous hcompact

/-- The exact R2 weighted planar mass bound for the real-offset shell. -/
theorem packet8GaussianPartialShellKernel_weighted_planar_mass
    (D : AdaptedInfraredCutoffData) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ j : ℕ, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ chirality : Bool,
        Integrable (fun x : ℝ × ℝ =>
          ‖shellInverseFourierInterpolation
            (packet8GaussianPartialShellMultiplier D j θ chirality) x‖ *
            ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖))) ∧
        (∫ x : ℝ × ℝ,
          ‖shellInverseFourierInterpolation
            (packet8GaussianPartialShellMultiplier D j θ chirality) x‖ *
            ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖))) ≤
          C * Real.rpow 2 (-(j : ℝ)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hdec⟩ :=
    packet8GaussianPartialShellKernel_envelope D
  let G := fun x : ℝ × ℝ =>
    (1 + ‖x‖)^2 * Real.exp (-(c₀ / 2) * Real.sqrt ‖x‖)
  let I := ∫ x, G x
  have hG := packet8GaussianUVPlanarWeight_integrable (c₀ / 2) (by positivity)
  have hI : 0 ≤ I := integral_nonneg (fun _ => by dsimp [G]; positivity)
  refine ⟨c₀ / 4, C₀ * (I + 1), by positivity, by positivity, ?_⟩
  intro j θ hθ₀ hθ₁ chirality
  let s : ℝ := Real.rpow 2 (j : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : 1 ≤ s := by
    dsimp [s]
    rw [Real.rpow_natCast]
    exact_mod_cast (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ)))
  let F := shellInverseFourierInterpolation
    (packet8GaussianPartialShellMultiplier D j θ chirality)
  let P := fun x : ℝ × ℝ => ‖F x‖ *
    ((1 + ‖x‖)^2 * Real.exp (2 * (c₀ / 4) * Real.sqrt ‖x‖))
  have hcont : Continuous F :=
    packet8GaussianPartialShellKernel_continuous D j hθ₀ hθ₁ chirality
  have hP : Continuous P := by unfold P; fun_prop
  have hM : Integrable (fun x : ℝ × ℝ => C₀ * s * G (s • x)) :=
    (hG.comp_smul hs.ne').const_mul _
  have hdom (x : ℝ × ℝ) : P x ≤ C₀ * s * G (s • x) := by
    have hgrow : ‖x‖ ≤ s * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) hs₁
    have hnorm : s * ‖x‖ ≤ s * momentumNorm x :=
      mul_le_mul_of_nonneg_left (momentumProductNorm_le x) hs.le
    have hexp : Real.exp (-c₀ * Real.sqrt (s * momentumNorm x)) ≤
        Real.exp (-c₀ * Real.sqrt (s * ‖x‖)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_le_sqrt hnorm]
    have hroot := Real.sqrt_le_sqrt hgrow
    have hkernel : ‖F x‖ ≤ C₀ * s * Real.exp
        (-c₀ * Real.sqrt (s * ‖x‖)) := by
      exact (hdec j hθ₀ hθ₁ chirality x).trans
        (mul_le_mul_of_nonneg_left hexp (by positivity))
    have hweight : (1 + ‖x‖)^2 * Real.exp ((c₀ / 2) * Real.sqrt ‖x‖) ≤
        (1 + s * ‖x‖)^2 * Real.exp ((c₀ / 2) * Real.sqrt (s * ‖x‖)) := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (by positivity) (by nlinarith [hgrow]) 2
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hroot (by positivity))
      · positivity
      · positivity
    have hweight' : (1 + ‖x‖)^2 * Real.exp (2 * (c₀ / 4) * Real.sqrt ‖x‖) ≤
        (1 + s * ‖x‖)^2 * Real.exp ((c₀ / 2) * Real.sqrt (s * ‖x‖)) := by
      simpa [show 2 * (c₀ / 4) = c₀ / 2 by ring] using hweight
    calc
      P x ≤ (C₀ * s * Real.exp (-c₀ * Real.sqrt (s * ‖x‖))) *
          ((1 + s * ‖x‖)^2 * Real.exp ((c₀ / 2) * Real.sqrt (s * ‖x‖))) := by
        unfold P
        exact mul_le_mul hkernel hweight' (by positivity) (by positivity)
      _ = C₀ * s * G (s • x) := by
        unfold G
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        rw [show -(c₀ / 2) * Real.sqrt (s * ‖x‖) =
          -c₀ * Real.sqrt (s * ‖x‖) + (c₀ / 2) * Real.sqrt (s * ‖x‖) by ring,
          Real.exp_add]
        ring
  have hPi : Integrable P := hM.mono' hP.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg
        (show 0 ≤ P x by dsimp [P]; positivity)] using hdom x)
  refine ⟨hPi, ?_⟩
  change (∫ x, P x) ≤ _
  calc
    _ ≤ ∫ x, C₀ * s * G (s • x) := integral_mono hPi hM hdom
    _ = C₀ * I * s⁻¹ := by
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs.le)]
      rw [show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change C₀ * s * ((s ^ 2)⁻¹ * I) = _
      field_simp
    _ ≤ C₀ * (I + 1) * Real.rpow 2 (-(j : ℝ)) := by
      have hpowInv : Real.rpow 2 (-(j : ℝ)) =
          (Real.rpow 2 (j : ℝ))⁻¹ := by
        change (2 : ℝ) ^ (-(j : ℝ)) = ((2 : ℝ) ^ (j : ℝ))⁻¹
        exact Real.rpow_neg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)) (j : ℝ)
      rw [hpowInv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : I ≤ I + 1) hC₀.le)
        (inv_nonneg.mpr hs.le)

end TiltedIsing.Impl.RG.Weak51

end
