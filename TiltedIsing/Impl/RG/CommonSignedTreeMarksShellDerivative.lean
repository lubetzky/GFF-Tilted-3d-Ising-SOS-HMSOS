-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksColorDerivative
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksOneStepIdentification

import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalIntegration
import TiltedIsing.Impl.RG.CommonSignedTreeMarksDiscEnvelope
import Mathlib.Tactic

/-! # The production shell differential for an affine covariance variation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The derivative at one canonical self or branching address. A
branch keeps the same sibling factorial, and the identity carry has
no contribution to a covariance variation. -/
@[expose] noncomputable def signedCovarianceStepCoefficient
    {p : Fin 2 → ℝ × ℝ} (g dg : JetKernelOneStepPairingData p) (s cΓ : ℝ)
    (V : JetKernel p) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    JetPropagatorMarkOneStepIndex → ℂ
  | .inl a => signedCovarianceDatumCoefficient a.datum g dg s cΓ (fun _ => V) n α x
  | .inr a => signedCovarianceDatumCoefficient a.2 g dg s cΓ (fun _ => V) n α x

private theorem add_betaKernel_one_eq_integration {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (j : ℕ) (V : JetKernel p) :
    V.add (G.betaKernel j 1 V) = G.integration j V := by
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernelIntegration.betaKernel, JetKernelIntegration.integration,
    JetKernel.normalize, JetKernel.add, inv_one, one_pow, one_mul, add_assoc]

/-- The actual untruncated shell in a fixed prepared input chart has
a complex differential in every affine covariance pencil with
relative primitive line and Gram control. Its Banach-valued
derivative is the signed sum of canonical self and branch terms. -/
theorem canonicalIntegration_hasDerivAt_signedCovariance
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    (g dg : JetKernelOneStepPairingData p) (c₁ cΓ d m : ℝ)
    (S : JetKernelTreeShellControl g Q.κ (2 * Q.s) c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ (2 * Q.s) (d * c₁) (d * cΓ))
    (hd : 0 < d) (hm : 0 ≤ m)
    (hreserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt (2 * cΓ) / Q.ρ) ≤ 1)
    (V : JetKernel p) (hV : V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal m)
    (hsmall : ((2 * c₁) / (2 * cΓ)) * m ≤ 1) :
    ∃ (B : ℂ → JetKernelTreeFullSpace p Q) (M : JetPropagatorMarkOneStepIndex → JetKernelTreeFullSpace p Q)
      (D : JetKernelTreeFullSpace p Q),
      (∀ θ, ‖θ‖ ≤ d⁻¹ → (B θ).val =
        (jetKernelCanonicalIntegration (fun _ => g.perturb dg θ)).integration 0 V) ∧
      HasDerivAt B D 0 ∧ HasSum M D ∧ Summable (fun a => ‖M a‖) ∧
      ∀ a n α x, (M a).val.value n α x = signedCovarianceStepCoefficient g dg
        (2 * Q.s) cΓ V n α x a := by
  let N := jetPropagatorMarkOneStepDatum g dg V 1
  let u := jetPropagatorMarkOneStepEnvelope V Q.κ Q.ρ (2 * Q.s) (2 * c₁) (2 * cΓ) 1
  have hfinite : V.FiniteAt Q.κ Q.ρ (2 * Q.s) := hV.trans_lt ENNReal.ofReal_lt_top
  have hu : Summable u :=
    (jetPropagatorMarkOneStepEnvelope_summable V Q.κ Q.ρ (2 * Q.s)
      (2 * c₁) (2 * cΓ) 0 m 1 Q.rho_pos (by positivity [Q.scale_pos])
      (by positivity [S.line_pos]) (by positivity [S.gram_pos]) hm
      (by norm_num) (by simp) (by simpa using hreserve) hV hsmall).1
  have hp (a : JetPropagatorMarkOneStepIndex) :
      ∃ F : ℂ → JetKernelTreeFullSpace p Q, Differentiable ℂ F ∧
        (∀ θ, (F θ).val = N θ a) ∧ (∀ θ, ‖θ‖ ≤ d⁻¹ → ‖F θ‖ ≤ u a) := by
    cases a with
    | inl a =>
      exact jetPropagatorMark_full_datum_path a.datum Q hκ.le g dg c₁ cΓ d 1 S T hd
        one_ne_zero (fun _ => V) (fun _ => hfinite)
    | inr a =>
      exact jetPropagatorMark_full_datum_path a.2 Q hκ.le g dg c₁ cΓ d 1 S T hd
        one_ne_zero (fun _ => V) (fun _ => hfinite)
  choose f hf he hb using hp
  let F := fun θ => ∑' a, f a θ
  let M := fun a => deriv (f a) 0
  have hf' a := (hf a).diffContOnCl (s := Metric.ball (0 : ℂ) d⁻¹)
  have hbound (a : JetPropagatorMarkOneStepIndex) : 0 ≤ u a :=
    (norm_nonneg _).trans (hb a 0 (by simpa only [norm_zero] using (inv_pos.mpr hd).le))
  have hcircle (I : Finset JetPropagatorMarkOneStepIndex) (w : ℂ)
      (hw : w ∈ sphere 0 d⁻¹) : ∑ a ∈ I, ‖f a w‖ ≤ ∑' a, u a := by
    have hw' : ‖w‖ ≤ d⁻¹ := by
      simpa only [mem_sphere, dist_zero_right] using (mem_sphere.mp hw).le
    exact (Finset.sum_le_sum fun a _ => hb a w hw').trans (hu.sum_le_tsum I (fun a _ => hbound a))
  obtain ⟨hdF, hdMass⟩ := hasDerivAt_tsum_of_finset_disc_mass f d⁻¹ (∑' a, u a)
    (inv_pos.mpr hd) hf' hcircle 0 (mem_ball_self (div_pos (inv_pos.mpr hd) (by norm_num)))
  have hsF (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) : Summable (fun a => ‖f a θ‖) :=
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => hb a θ hθ)
  have hval (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) :
      (F θ).val = (jetKernelCanonicalIntegration (fun _ => g.perturb dg θ)).betaKernel 0 1 V := by
    have hn (a : JetPropagatorMarkOneStepIndex) :
        ENNReal.ofReal ‖f a θ‖ = ((f a θ).val.normAt Q.κ Q.ρ Q.s) := by
      exact ENNReal.ofReal_toReal (f a θ).property.ne
    have hmass : (∑' a, (N θ a).normAt Q.κ Q.ρ Q.s) < ⊤ := by
      simp_rw [← he, ← hn]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hsF θ hθ)]
      exact ENNReal.ofReal_lt_top
    have hEq := jetKernelTreeFullSpace_tsum_val Q (fun a => f a θ) (hsF θ hθ)
    simp only [he] at hEq
    exact hEq.trans (jetPropagatorMarkOneStepDatum_tsum_eq g dg V 1 θ
      (jetKernelTree_coefficient_summable_all (N θ) Q.κ Q.ρ Q.s Q.rho_pos Q.scale_pos hmass))
  have hcarry : V.FiniteAt Q.κ Q.ρ Q.s := by
    have hh := V.pretrimNorm_le_twice_normAt Q.κ Q.ρ (2 * Q.s) Q.rho_pos S.scale_pos
    have hpre := hh.trans_lt (ENNReal.mul_lt_top (by simp) hfinite)
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      (JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le S.scale_pos.le hpre)
  let A : JetKernelTreeFullSpace p Q := ⟨V, hcarry⟩
  refine ⟨fun θ => A + F θ, M, ∑' a, M a, ?_, hdF.const_add A, hdMass.of_norm.hasSum, hdMass, ?_⟩
  · intro θ hθ
    change V.add (F θ).val = _
    rw [hval θ hθ, add_betaKernel_one_eq_integration]
  intro a n α x
  have hlow (k : ℕ) (hk : k < 2) (l : Fin k → JetLeg) (y : Fin k → ℤ × ℤ) :
      signedCovarianceStepCoefficient g dg (2 * Q.s) cΓ V k l y a = 0 := by
    cases a with
    | inl a =>
      have ha : 2 ≤ a.datum.external := a.datum.nonconstant
      simp only [signedCovarianceStepCoefficient, signedCovarianceDatumCoefficient,
        dite_eq_right (ne_of_lt (hk.trans_le ha))]
    | inr a =>
      have ha : 2 ≤ a.2.external := a.2.nonconstant
      simp only [signedCovarianceStepCoefficient, signedCovarianceDatumCoefficient,
        dite_eq_right (ne_of_lt (hk.trans_le ha))]
  rcases n with _ | _ | n
  · rw [(M a).val.support 0 α (by omega) x, hlow 0 (by decide)]
  · rw [(M a).val.support 1 α (by omega) x, hlow 1 (by decide)]
  · let ev := jetKernelTreeFullCoefficientCLM (p := p) Q n α x
    have h := ev.hasFDerivAt.comp_hasDerivAt 0 (hf a 0).hasDerivAt
    have h' : HasDerivAt (fun θ => (N θ a).value (n + 2) α x)
        ((M a).val.value (n + 2) α x) 0 := by
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
      change _ = (f a θ).val.value (n + 2) α x
      rw [he]
    apply h'.unique
    cases a with
    | inl a =>
      exact normalizedDatum_hasDerivAt_signedCovarianceCoefficient a.datum g dg Q.κ Q.ρ
        (2 * Q.s) c₁ cΓ d S T hd Q.rho_pos (fun _ => V) (fun _ => hfinite) _ α x
    | inr a =>
      exact normalizedDatum_hasDerivAt_signedCovarianceCoefficient a.2 g dg Q.κ Q.ρ
        (2 * Q.s) c₁ cΓ d S T hd Q.rho_pos (fun _ => V) (fun _ => hfinite) _ α x

end TiltedIsing.Impl.RG.Packet3
