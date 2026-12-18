-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceSelectedAnalytic
public import TiltedIsing.Impl.RG.JetKernelCanonicalFlow
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksOneStepIdentification
import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalIntegration

/-! # Scalar-path analyticity of the unrescaled reference integration

Lemma 5.22 [`lem:reference-history-derivatives`]. The pinned estimates give analyticity of each color
datum. The datum-summed norm bound justifies the signed outer series on
the same open disc as the incoming kernels.
-/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Metric
open scoped BigOperators ENNReal Topology

private theorem referenceCoefficient_weight_inv_nonneg
    (Q : JetKernelTreeNormParameters) (n : ℕ)
    (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
    0 ≤ (jetKernelTreeFullCoefficientWeight Q n a x)⁻¹ := by
  apply inv_nonneg.mpr
  unfold jetKernelTreeFullCoefficientWeight
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (pow_nonneg Q.rho_pos.le _) (Real.rpow_nonneg Q.scale_pos.le _))
      (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (mul_nonneg (pow_nonneg Q.scale_pos.le _) (Real.exp_pos _).le)

private theorem referenceCoefficient_finset_sum_le
    {p : Fin 2 → ℝ × ℝ} {I : Type*}
    (Q : JetKernelTreeNormParameters) (K : I → JetKernel p)
    {u : I → ℝ} (hu : Summable u) (hun : ∀ i, 0 ≤ u i)
    (hK : ∀ i, (K i).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal (u i))
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ)
    (T : Finset I) :
    ∑ i ∈ T, ‖(K i).value (n + 2) a x‖ ≤
      (jetKernelTreeFullCoefficientWeight Q n a x)⁻¹ * ∑' i, u i := by
  let w := (jetKernelTreeFullCoefficientWeight Q n a x)⁻¹
  have hw : 0 ≤ w := referenceCoefficient_weight_inv_nonneg Q n a x
  have hi (i : I) : ‖(K i).value (n + 2) a x‖ ≤ w * u i := by
    let F : JetKernelTreeFullSpace p Q := ⟨K i, (hK i).trans_lt ENNReal.ofReal_lt_top⟩
    refine (jetKernelTreeFullSpace_coefficient_bound Q n a x F).trans (mul_le_mul_of_nonneg_left ?_ hw)
    change ((K i).normAt Q.κ Q.ρ Q.s).toReal ≤ u i
    simpa only [ENNReal.toReal_ofReal (hun i)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK i)
  calc
    _ ≤ ∑ i ∈ T, w * u i := Finset.sum_le_sum (fun i _ => hi i)
    _ = w * ∑ i ∈ T, u i := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hu.sum_le_tsum _ (fun i _ => hun i)) hw

set_option backward.isDefEq.respectTransparency false in
/-- The actual unrescaled canonical integration has analytic
coefficients on the incoming scalar disc, uniformly as a domain over
the output degree and positions. Inputs may vary along with the
reference shell. -/
theorem coefficientRgReferenceIntegration_coeff_analytic_of_shellControl
    (D : AdaptedInfraredCutoffData) (k : ℕ) (V : ℂ → JetKernel D.shell.p)
    (z : ℂ → ℕ → ℂ) (c : ℂ) {R κ ρ s c₁ cΓ M : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hreserve : 1 / Real.sqrt (2 * ‖(1 : ℂ)‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hsmall : (c₁ / cΓ) * M ≤ 1)
    (hz : ∀ u ∈ ball c R, AnalyticAt ℂ (fun t => z t k) u ∧ ‖z u k‖ < 1)
    (hcoeff : ∀ u ∈ ball c R, ∀ n a x, AnalyticAt ℂ (fun t => (V t).value n a x) u)
    (hV : ∀ u ∈ ball c R, (V u).normAt κ ρ s ≤ ENNReal.ofReal M)
    (hS : ∀ u ∈ ball c R, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (z u) true k)) κ s c₁ cΓ)) :
    let g (u : ℂ) := sourceRGShellPairing D (criticalComplexShells D (z u) true k)
    let U (u : ℂ) := (jetKernelCanonicalIntegration (fun _ => g u)).integration k (V u)
    (∀ n a x, AnalyticOnNhd ℂ (fun u => (U u).value n a x) (ball c R)) ∧
      ∀ u ∈ ball c R, (U u).normAt κ ρ (s / 2) ≤ ENNReal.ofReal
        (2 * M + (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * M +
          2 * (c₁ / cΓ) * M ^ 2)) := by
  intro g U
  have hlocal (u : ℂ) (hu : u ∈ ball c R) :
      ∃ t > 0, closedBall u t ⊆ ball c R := by
    let t := (R - dist u c) / 2
    have ht : 0 < t := half_pos (sub_pos.mpr (mem_ball.mp hu))
    refine ⟨t, ht, fun v hv => mem_ball.mpr ?_⟩
    have h := dist_triangle v u c
    have hb := mem_closedBall.mp hv
    dsimp only [t] at hb
    linarith [mem_ball.mp hu]
  have hdata {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (n a x) :
      AnalyticOnNhd ℂ (fun u =>
        (JetKernel.oneStepColorContraction (g u) (r + 1) d (fun _ => V u)).value n a x)
        (ball c R) := by
    by_cases hn : n = d.external
    · subst n
      intro u hu
      obtain ⟨t, ht, hu'⟩ := hlocal u hu
      exact coefficientRgReferenceColorContraction_analytic_of_shellControl D k d (fun v _ => V v) z
        u ht hρ hs (fun v hv => hz v (hu' hv)) (fun v hv _ => hcoeff v (hu' hv) _)
        (fun _ => M) (fun _ => hM) (fun v hv _ => hV v (hu' (sphere_subset_closedBall hv)))
        (fun v hv => hS v (hu' (sphere_subset_closedBall hv))) a x u (mem_ball_self (half_pos ht))
    · have he (u : ℂ) :
          (JetKernel.oneStepColorContraction (g u) (r + 1) d (fun _ => V u)).value n a x = 0 := by
        unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
        exact dite_eq_right hn
      rw [funext he]
      exact fun _ _ => analyticAt_const
  let I := JetPropagatorMarkOneStepIndex
  let J (u : ℂ) : I → JetKernel D.shell.p := jetPropagatorMarkOneStepDatum (g u) (g u) (V u) 1 0
  have hg (u : ℂ) : (g u).perturb (g u) 0 = g u := by
    cases g u
    simp [JetKernelOneStepPairingData.perturb]
  have hJ (i : I) (n a x) :
      AnalyticOnNhd ℂ (fun u => (J u i).value n a x) (ball c R) := by
    intro u hu
    rcases i with d | ⟨r, d⟩
    · simpa only [J, jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum,
        hg, JetKernel.normalize, JetKernel.smul, zero_add, Nat.factorial_one, Nat.cast_one, inv_one,
        one_pow, one_mul] using hdata d.datum n a x u hu
    · simp only [J, jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum, hg,
        JetKernel.normalize, JetKernel.smul, inv_one, one_pow, one_mul]
      exact analyticAt_const.mul (hdata d n a x u hu)
  let Q : JetKernelTreeNormParameters := ⟨κ, ρ, s / 2, hρ, half_pos hs⟩
  let B := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 * M +
    2 * (c₁ / cΓ) * M ^ 2
  have hmass (u : ℂ) (hu : u ∈ ball c R) :
      ∃ U : I → ℝ, Summable U ∧ (∀ i, 0 ≤ U i) ∧ (∑' i, U i) ≤ B ∧
        ∀ i, (J u i).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal (U i) := by
    let U := jetPropagatorMarkOneStepEnvelope (V u) κ ρ s c₁ cΓ 1
    have hb := jetPropagatorMarkOneStepEnvelope_summable (V u) κ ρ s c₁ cΓ 0 M 1
      hρ hs hc₁.le hcΓ hM (by norm_num) (by simp) hreserve (hV u hu) hsmall
    let S := (hS u hu).some
    have hfin : (V u).FiniteAt κ ρ s := (hV u hu).trans_lt ENNReal.ofReal_lt_top
    have hpre (i : I) : (J u i).pretrimNorm κ ρ s ≤ ENNReal.ofReal (U i) := by
      rcases i with d | ⟨r, d⟩
      · simpa only [J, U, jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum, hg,
          jetPropagatorMarkOneStepEnvelope] using
          jetPropagatorMarkCanonicalEnvelope_pretrim_bound d.datum (g u) κ ρ s c₁ cΓ 1 S hρ one_ne_zero
            (fun _ => V u) (fun _ => hfin)
      · simpa only [J, U, jetPropagatorMarkOneStepDatum, jetPropagatorMarkNormalizedDatum, hg,
          jetPropagatorMarkOneStepEnvelope] using
          jetPropagatorMarkCanonicalEnvelope_pretrim_bound d (g u) κ ρ s c₁ cΓ 1 S hρ one_ne_zero
            (fun _ => V u) (fun _ => hfin)
    have hn (i : I) : 0 ≤ U i := by
      rcases i with d | ⟨r, d⟩
      · exact jetPropagatorMarkCanonicalEnvelope_nonneg d.datum (fun _ => V u) κ ρ s c₁ cΓ 1 hρ hs hc₁.le hcΓ.le
      · exact jetPropagatorMarkCanonicalEnvelope_nonneg d (fun _ => V u) κ ρ s c₁ cΓ 1 hρ hs hc₁.le hcΓ.le
    exact ⟨U, hb.1, hn, hb.2, fun i =>
      ((J u i).normAt_half_le_pretrimNorm κ ρ s hκ hs.le).trans (hpre i)⟩
  have hfinite (u : ℂ) (hu : u ∈ ball c R) : (∑' i, (J u i).normAt Q.κ Q.ρ Q.s) < ⊤ := by
    obtain ⟨U, hU, hn, _, hm⟩ := hmass u hu
    apply (ENNReal.tsum_le_tsum hm).trans_lt
    rw [← ENNReal.ofReal_tsum_of_nonneg hn hU]
    exact ENNReal.ofReal_lt_top
  have hid (u : ℂ) (hu : u ∈ ball c R) :
      (jetKernelCanonicalIntegration (fun _ => g u)).integration k (V u) =
        (V u).add (JetKernel.tsum (J u)) := by
    have hh := jetPropagatorMarkOneStepDatum_tsum_eq (g u) (g u) (V u) 1 0
      (jetKernelTree_coefficient_summable_all _ Q.κ Q.ρ Q.s Q.rho_pos Q.scale_pos (hfinite u hu))
    apply JetKernel.ext_value
    funext n a x
    have hv := congrArg (fun K : JetKernel D.shell.p => K.value n a x) hh
    simp only [JetKernelIntegration.betaKernel, hg, JetKernel.normalize,
      inv_one, one_pow, one_mul, JetKernel.add] at hv
    simp only [JetKernelIntegration.integration, JetKernel.add, add_assoc]
    exact congrArg ((V u).value n a x + ·) hv.symm
  constructor
  swap
  · intro u hu
    obtain ⟨E, hE, hn, hB, hm⟩ := hmass u hu
    have hBn : 0 ≤ B := (tsum_nonneg hn).trans hB
    have hJsum : (∑' i, (J u i).normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal B := by
      apply (ENNReal.tsum_le_tsum hm).trans
      rw [← ENNReal.ofReal_tsum_of_nonneg hn hE]
      exact ENNReal.ofReal_le_ofReal hB
    have hcarry := ((V u).normAt_half_le_pretrimNorm κ ρ s hκ hs.le).trans
      (((V u).pretrimNorm_le_twice_normAt κ ρ s hρ hs).trans
        (mul_le_mul_right (hV u hu) 2))
    change (U u).normAt κ ρ (s / 2) ≤ ENNReal.ofReal (2 * M + B)
    change ((jetKernelCanonicalIntegration (fun _ => g u)).integration k (V u)).normAt κ ρ (s / 2) ≤ _
    rw [hid u hu, ENNReal.ofReal_add (by positivity : 0 ≤ 2 * M) hBn]
    refine (JetKernel.add_normAt_le _ _ κ ρ (s / 2) (half_pos hs).le).trans (add_le_add ?_ ?_)
    · simpa only [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ENNReal.ofReal_ofNat] using! hcarry
    · exact (JetKernel.tsum_normAt_le _ Q.κ Q.ρ Q.s).trans hJsum
  intro n a x u hu
  obtain ⟨t, ht, ht'⟩ := hlocal u hu
  have heq : (fun v => ((V v).add (JetKernel.tsum (J v))).value n a x) =ᶠ[𝓝 u]
      (fun v => ((jetKernelCanonicalIntegration (fun _ => g v)).integration k (V v)).value n a x) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with v hv
    exact congrArg (fun K : JetKernel D.shell.p => K.value n a x) (hid v hv).symm
  apply AnalyticAt.congr _ heq
  simp only [JetKernel.add, JetKernel.tsum]
  apply (hcoeff u hu n a x).add
  rcases n with _ | _ | n
  · have hzero (v : ℂ) (i : I) : (J v i).value 0 a x = 0 := (J v i).support 0 a (by omega) x
    simpa only [hzero, tsum_zero] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) u)
  · have hzero (v : ℂ) (i : I) : (J v i).value 1 a x = 0 := (J v i).support 1 a (by omega) x
    simpa only [hzero, tsum_zero] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) u)
  · let w := (jetKernelTreeFullCoefficientWeight Q n a x)⁻¹
    have hw : 0 ≤ w := referenceCoefficient_weight_inv_nonneg Q n a x
    apply coefficientRgReference_series_analytic_of_circle (fun i v => (J v i).value (n + 2) a x)
      u (B := w * B) ht _ _ u (mem_ball_self (half_pos ht))
    · intro i v hv
      exact (hJ i (n + 2) a x v (ht' hv)).differentiableAt.differentiableWithinAt
    · intro v hv T
      obtain ⟨U, hU, hn, hB, hm⟩ := hmass v (ht' (sphere_subset_closedBall hv))
      exact (referenceCoefficient_finset_sum_le Q (J v) hU hn hm n a x T).trans
        (mul_le_mul_of_nonneg_left hB hw)

end TiltedIsing.Impl.RG
