-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarShellImageSpatial
public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
public import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import TiltedIsing.Impl.RG.ReferenceDensityTorusGreenRiemann
import TiltedIsing.Impl.RG.ReferenceUVShellMass
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Weighted mass of a marked shell image on a close lift -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem finiteShell_sub_planar_central_bound
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (ω : Bool) (x : ℝ × ℝ),
      h ≤ M → cstar ≤ L * (2 : ℝ)^h → ‖x‖ ≤ L/2 →
      ‖referenceDensityFiniteTorusShellKernel L hL M h ω x -
        shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h ω) (-x)‖ ≤
        A * (2 : ℝ)^h * Real.exp (-a * √((2 : ℝ)^h * L)) *
          Real.exp (-a * √((2 : ℝ)^h * ‖x‖)) := by
  obtain ⟨A, a, hA, ha, hclose⟩ := referencePlanar_finiteShell_sub_planar_spatial_bound cstar hcstar
  obtain ⟨B, b, hB, hb, htorus⟩ := referenceUV_finiteShell_decay cstar hcstar
  obtain ⟨D, d, hD, hd, hplane⟩ := referenceDensityShellProfilePropagator_inverse_fourier_decay
  let c := min a (min b d / 4)
  have hc : 0 < c := lt_min ha (by positivity [lt_min hb hd])
  refine ⟨max A (B+D), c, lt_of_lt_of_le hA (le_max_left _ _), hc, ?_⟩
  intro L hL M h ω x hh hs hx
  let s := (2 : ℝ)^h
  have hs₀ : 0 < s := by unfold s; positivity
  by_cases hn : ‖x‖ ≤ L/4
  · refine (hclose L hL M h ω x hh hs hn).trans ?_
    have hca : c ≤ a := min_le_left _ _
    gcongr
    · exact le_max_left _ _
  · have hfar : √(s*L) ≤ 2 * √(s*‖x‖) := by
      have hmul : s*L ≤ 4*(s*‖x‖) := by
        linarith [mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hn)) hs₀.le]
      calc
        _ ≤ √(4*(s*‖x‖)) := Real.sqrt_le_sqrt hmul
        _ = _ := by
          have h4 : √(4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [Real.sqrt_mul (by norm_num), h4]
    have hexp (v : ℝ) (hv : min b d ≤ v) :
        Real.exp (-v * √(s*‖x‖)) ≤
          Real.exp (-c * √(s*L)) * Real.exp (-c * √(s*‖x‖)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hcv : 4*c ≤ v := by
        linarith [min_le_right a (min b d / 4)]
      nlinarith [mul_le_mul_of_nonneg_left hfar hc.le,
        mul_le_mul_of_nonneg_right hcv (Real.sqrt_nonneg (s*‖x‖)),
        mul_nonneg hc.le (Real.sqrt_nonneg (s*‖x‖))]
    have hP : ‖shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator h ω) (-x)‖ ≤
        D * s * Real.exp (-d * √(s*‖x‖)) := by
      apply (hplane h ω (-x)).trans
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      have hnorm := momentumProductNorm_le (-x)
      rw [norm_neg] at hnorm
      exact mul_le_mul_of_nonpos_left
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnorm hs₀.le)) (neg_nonpos.mpr hd.le)
    let e := Real.exp (-c * √(s*L)) * Real.exp (-c * √(s*‖x‖))
    calc
      _ ≤ ‖referenceDensityFiniteTorusShellKernel L hL M h ω x‖ +
            ‖shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h ω) (-x)‖ :=
        norm_sub_le _ _
      _ ≤ B*s*e + D*s*e := add_le_add
        ((htorus L hL M h ω x hh hs hx).trans
          (mul_le_mul_of_nonneg_left (hexp b (min_le_left _ _)) (by positivity)))
        (hP.trans (mul_le_mul_of_nonneg_left (hexp d (min_le_right _ _)) (by positivity)))
      _ = (B+D)*s*e := by ring
      _ ≤ _ := by
        rw [mul_assoc (max A (B+D) * s)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hs₀.le) (by unfold e; positivity)

/-- Marked tree line. In the common central chart the actual
torus-minus-planar shell pays an image gain in the Steiner edge integral.
The edge weight may be taken at any nonnegative scale below the shell scale,
including at a negative dyadic stopping scale. The scale prefactor comes
from the two-dimensional change of variables in the shell envelope. -/
theorem referencePlanar_finiteShell_sub_planar_markedMass
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (ω : Bool) (κ t : ℝ),
        h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 ≤ κ → κ ≤ κ₀ →
        0 ≤ t → t ≤ (2 : ℝ)^h →
        (∫⁻ x : ℝ × ℝ in Metric.closedBall 0 (L / 2),
          ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
            ‖referenceDensityFiniteTorusShellKernel L hL M h ω x -
              shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h ω) (-x)‖ₑ)
        ≤ ENNReal.ofReal (C * (2 : ℝ)^(-h) * Real.exp (-c * √((2 : ℝ)^h * L))) := by
  obtain ⟨A, a, hA, ha, hbound⟩ :=
    finiteShell_sub_planar_central_bound cstar hcstar
  let G (x : ℝ × ℝ) := (1 + ‖x‖)^2 * Real.exp (-(a/2) * √‖x‖)
  let I := ∫ x, G x
  have hG := referenceUV_planar_weight_integrable (a/2) (by positivity)
  have hI : 0 ≤ I := integral_nonneg (fun _ => by unfold G; positivity)
  refine ⟨A * (I+1), a, a/4, by positivity, ha, by positivity, ?_⟩
  intro L hL M h ω κ t hh hs hκ hκ₀ ht hts
  let s := (2 : ℝ)^h
  have hs₀ : 0 < s := by unfold s; positivity
  let e := Real.exp (-a * √(s*L))
  let H (x : ℝ × ℝ) := A * s * e * G (s • x)
  have hH : Integrable H := (hG.comp_smul hs₀.ne').const_mul _
  have hH₀ : ∀ x, 0 ≤ H x := fun _ => by unfold H e G; positivity
  calc
    _ ≤ ∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2), ENNReal.ofReal (H x) := by
      apply setLIntegral_mono' measurableSet_closedBall
      intro x hx
      have hx' : ‖x‖ ≤ L/2 := by simpa [dist_zero_right] using hx
      have hnorm : ‖t • x‖ ≤ s * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
        exact mul_le_mul_of_nonneg_right hts (norm_nonneg _)
      have hexp : 2 * κ * √‖t • x‖ ≤ (a/2) * √(s * ‖x‖) :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by unfold referenceUV_steinerEdgeWeight; positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [referenceUV_steinerEdgeWeight, dist_zero_right]
      calc
        _ ≤ ((1+s*‖x‖)^2 * Real.exp ((a/2)*√(s*‖x‖))) *
              (A*s*e * Real.exp (-a * √(s*‖x‖))) := by
          apply mul_le_mul _ (hbound L hL M h ω x hh hs hx') (norm_nonneg _) (by positivity)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
            (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _) (by positivity)
        _ = H x := by
          unfold H G
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs₀,
            show -(a/2)*√(s*‖x‖) = a/2*√(s*‖x‖) + -a*√(s*‖x‖) by ring,
            Real.exp_add]
          ring
    _ ≤ ∫⁻ x, ENNReal.ofReal (H x) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (A * I * s⁻¹ * e) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hH (ae_of_all _ hH₀)]
      unfold H
      rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hs₀.le),
        show Module.finrank ℝ (ℝ × ℝ) = 2 by simp, smul_eq_mul]
      change ENNReal.ofReal (A*s*e*((s^2)⁻¹*I)) = _
      congr 1
      field_simp
    _ ≤ _ := by
      rw [zpow_neg]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) (Real.exp_nonneg _)

private theorem finiteShell_weightedDefect_measurable
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (ω : Bool) (κ t : ℝ) :
    Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
        ‖referenceDensityFiniteTorusShellKernel L hL M h ω x -
          shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h ω) (-x)‖ₑ) := by
  have hplane := Reference.continuous_shellInverseFourierInterpolation
    (referenceDensityShellProfilePropagator_contDiff h ω).continuous
    (referenceDensityShellProfilePropagator_hasCompactSupport h ω)
  have htorus : Continuous (referenceDensityFiniteTorusShellKernel L hL M h ω) := by
    unfold referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hweight : Continuous (fun x : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (t • x) 0) := by
    simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
    fun_prop
  exact hweight.measurable.ennreal_ofReal.mul (htorus.sub (hplane.comp continuous_neg)).measurable.enorm

/-- The weighted defect at the central representative is measurable on the
torus, as the composition of a continuous planar function and the lift. -/
theorem referencePlanar_finiteShell_weightedDefect_measurable
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (ω : Bool) (κ t : ℝ) :
    Measurable (fun z : ReferenceUVSquareTorus L =>
      let x := referenceUV_squareCellLift L z
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
        ‖referenceDensityFiniteTorusShellKernel L hL M h ω x -
          shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h ω) (-x)‖ₑ) :=
  (finiteShell_weightedDefect_measurable L hL M h ω κ t).comp
    (referenceUV_squareCellLift_measurable L)

/-- The marked shell image mass in the Haar integral used for torus
contraction edges. Both shells are evaluated at the same central
representative before taking the difference. -/
theorem referencePlanar_finiteShell_sub_planar_markedHaarMass
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C c κ₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < κ₀ ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (ω : Bool) (κ t : ℝ),
        h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 ≤ κ → κ ≤ κ₀ →
        0 ≤ t → t ≤ (2 : ℝ)^h →
        (∫⁻ z : ReferenceUVSquareTorus L,
          let x := referenceUV_squareCellLift L z
          ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
            ‖referenceDensityFiniteTorusShellKernel L hL M h ω x -
              shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h ω) (-x)‖ₑ)
        ≤ ENNReal.ofReal (C * (2 : ℝ)^(-h) * Real.exp (-c * √((2 : ℝ)^h * L))) := by
  obtain ⟨C, c, κ₀, hC, hc, hκ₀, H⟩ :=
    referencePlanar_finiteShell_sub_planar_markedMass cstar hcstar
  refine ⟨C, c, κ₀, hC, hc, hκ₀, ?_⟩
  intro L _ hL M h ω κ t hh hs hκ hκ₀' ht hts
  let F (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (t • x) 0) *
    ‖referenceDensityFiniteTorusShellKernel L hL M h ω x -
      shellInverseFourierInterpolation (referenceDensityShellProfilePropagator h ω) (-x)‖ₑ
  have hF : Measurable F := finiteShell_weightedDefect_measurable L hL M h ω κ t
  change (∫⁻ z, F (referenceUV_squareCellLift L z)) ≤ _
  rw [(referenceUV_squareCellLift_preserving L).lintegral_comp hF]
  exact H L hL M h ω κ t hh hs hκ hκ₀' ht hts

end TiltedIsing.Impl.RG
