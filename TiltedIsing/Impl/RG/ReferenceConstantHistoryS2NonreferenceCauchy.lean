-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2NonreferenceAnalytic
public import TiltedIsing.Impl.RG.CoefficientRgComplexBetaCauchy
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # One enlargement for all history directions -/

public section

open Metric Set
open scoped Topology

namespace TiltedIsing.Impl.RG

private theorem historyLine_weighted_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X Y : E) {m e d a b : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hX : m * ‖X‖ ≤ e) (hY : m * ‖Y‖ ≤ e)
    (hd : m * ‖Y - X‖ ≤ d) (u : ℂ) :
    m * ‖X + u • (Y - X)‖ ≤ e + ‖u - (b : ℂ)‖ * d := by
  have hab' : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
  have heq : X + u • (Y - X) =
      (a : ℂ) • X + (b : ℂ) • Y + (u - (b : ℂ)) • (Y - X) := by
    calc
      _ = ((a : ℂ) + (b : ℂ)) • X + u • (Y - X) := by rw [hab', one_smul]
      _ = _ := by module
  rw [heq]
  calc
    _ ≤ m * (‖(a : ℂ) • X‖ + ‖(b : ℂ) • Y‖ + ‖(u - (b : ℂ)) • (Y - X)‖) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) hm
    _ = a * (m * ‖X‖) + b * (m * ‖Y‖) + ‖u - (b : ℂ)‖ * (m * ‖Y - X‖) := by
      simp only [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      ring
    _ ≤ _ := by
      nlinarith only [mul_le_mul_of_nonneg_left hX ha, mul_le_mul_of_nonneg_left hY hb,
        mul_le_mul_of_nonneg_left hd (norm_nonneg (u - (b : ℂ))), congrArg (· * e) hab]

private theorem historyLine_inDomain_of_ball
    (H H' : SourceCriticalComplexHistory) {e hq hl : ℝ}
    (hq₀ : 0 ≤ hq) (hl₀ : 0 ≤ hl) (hpos : 0 < hq + hl)
    (hH : H.InDomain e) (hH' : H'.InDomain e)
    (hq' : ∀ k, criticalFlowHistoryWeight k * ‖H'.q k - H.q k‖ ≤ hq)
    (hl' : ∀ k, ‖H'.lambda k - H.lambda k‖ ≤ hl)
    (c : ℂ) (hc : c ∈ segment ℝ (0 : ℂ) 1)
    (u : ℂ) (hu : u ∈ ball c (2 * (e / (hq + hl)))) :
    (coefficientRgComplexHistoryLine H H' u).InDomain (3 * e) := by
  obtain ⟨a, b, ha, hb, hab, hc⟩ := hc
  have hc' : (b : ℂ) = c := by simpa [Complex.real_smul] using hc
  have hu' : ‖u - (b : ℂ)‖ * (hq + hl) ≤ 2 * e := by
    rw [hc', ← dist_eq_norm]
    exact ((le_div_iff₀ hpos).mp (by
      rw [mul_div_assoc]
      exact (mem_ball.mp hu).le))
  have hq'' := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hl₀ : hq ≤ hq + hl)
    (norm_nonneg (u - (b : ℂ)))).trans hu'
  have hl'' := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hq₀ : hl ≤ hq + hl)
    (norm_nonneg (u - (b : ℂ)))).trans hu'
  refine ⟨fun k => ?_, fun k => ?_⟩
  · have hw : 0 ≤ criticalFlowHistoryWeight k := pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
    have h := historyLine_weighted_norm_le (H.q k) (H'.q k) hw ha hb hab
      (hH.1 k) (hH'.1 k) (hq' k) u
    exact h.trans (by linarith only [hq''])
  · have h := historyLine_weighted_norm_le (H.lambda k) (H'.lambda k) zero_le_one ha hb hab
      (by simpa only [one_mul] using hH.2 k) (by simpa only [one_mul] using hH'.2 k)
      (by simpa only [one_mul] using hl' k) u
    exact ((one_mul _).symm.trans_le h).trans (by linarith only [hl''])

/-- The complex derivative required by the residual estimate is
available on the closed Cauchy disc if the ordinary and reference shell
bounds hold throughout the thrice-enlarged history ball. One enlargement
works for each scale and for every affine direction (§5.4.2 [`sec:critical-flow`]). -/
theorem sourceCriticalComplexNonreferenceBeta_diffContOnCl_of_shellControl
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants)
    (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (V : JetKernel D.shell.p)
    (hV : (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * C.ε₀))
    (H H' : SourceCriticalComplexHistory) (j : ℕ) {e hq hl a b B : ℝ}
    (he : 0 < e) (hq₀ : 0 ≤ hq) (hl₀ : 0 ≤ hl) (hpos : 0 < hq + hl)
    (ha : 3 * e < a) (heC : 3 * e ≤ C.ε₀) (hb : 0 < b) (hbC : b ≤ C.ε₀)
    (hB : 0 ≤ B) (hsmall : B * D.shell.dStar.val ≤ 1 / 8)
    (hE : ∀ k ≤ j, ∀ w q, q ∈ adaptedInfraredMomentumAnnulus D k →
      ‖localDispersion D.shell w q - linearDispersion D.shell w q‖ ≤
        B * infraredScale D.shell k ^ 2)
    (hH : H.InDomain e) (hH' : H'.InDomain e)
    (hq' : ∀ k, criticalFlowHistoryWeight k * ‖H'.q k - H.q k‖ ≤ hq)
    (hl' : ∀ k, ‖H'.lambda k - H.lambda k‖ ≤ hl)
    (hz : ∀ l : ℕ → ℂ, (∀ k, ‖l k‖ ≤ 3 * e) →
      ∀ k, ‖criticalComplexScalarHistory D l k‖ < b)
    (hs : ∀ k, AnalyticOnNhd ℂ (criticalComplexPrefixScalar D k) (ball 0 a ×ˢ ball 0 b))
    (hS : ∀ U : SourceCriticalComplexHistory, U.InDomain (3 * e) →
      ∀ k ≤ j, ∀ ref : Bool, Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D (criticalComplexScalarHistory D U.lambda) ref k))
        C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) :
    ∀ c ∈ segment ℝ (0 : ℂ) 1,
      DiffContOnCl ℂ (fun u => sourceCriticalComplexNonreferenceBeta D V
        (coefficientRgComplexHistoryLine H H' u) j) (ball c (e / (hq + hl))) := by
  intro c hc
  let f := coefficientRgComplexHistoryLine H H'
  let R := e / (hq + hl)
  have hR : 0 < R := div_pos he hpos
  have hdom u hu := historyLine_inDomain_of_ball H H' hq₀ hl₀ hpos hH hH' hq' hl' c hc u hu
  have haq k u (_ : u ∈ ball c (2 * R)) : AnalyticAt ℂ (fun v => (f v).q k) u :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hal k u (_ : u ∈ ball c (2 * R)) : AnalyticAt ℂ (fun v => (f v).lambda k) u :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have han := sourceCriticalComplexNonreferenceBeta_analyticOnNhd_of_shellControl D C bounds V hV
    f j c ((by linarith : 0 < 3 * e).trans ha) hb hbC hB hsmall hE
    (fun u hu => ⟨fun k => ((hdom u hu).1 k).trans heC, fun k => ((hdom u hu).2 k).trans heC⟩)
    haq hal (fun u hu k => ⟨((hdom u hu).2 k).trans_lt ha, hz _ (hdom u hu).2 k⟩) hs
    (fun u hu => hS _ (hdom u hu))
  apply DifferentiableOn.diffContOnCl
  apply han.differentiableOn.mono
  exact closure_ball_subset_closedBall.trans (fun u hu =>
    mem_ball.mpr ((mem_closedBall.mp hu).trans_lt (by linarith)))

end TiltedIsing.Impl.RG
