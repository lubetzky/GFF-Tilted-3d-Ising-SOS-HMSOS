-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePretrimBeta
public import TiltedIsing.Impl.RG.JetKernelJointCarry
import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
import TiltedIsing.Impl.RG.JetKernelChartEvaluation
import Mathlib.Tactic

/-! # Analytic restart in the sampled irrelevant chart

The outgoing normalization acts on both the carry and the contractions.
 trimming kills the local carry, leaves the irrelevant carry intact,
and is continuous on the contracted output in the pretrim norm
(Lemma 5.22 [`lem:reference-history-derivatives`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Metric
open scoped ENNReal

private theorem referenceTrimmedIntegration_eq
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D (k + 1))
    (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ) (l : JetLocalCoefficients)
    (I : JetKernelTreeFiniteSpace p Q) (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (hf : (G.betaKernel k ζ ((JetKernel.localize p Q.s l).add I.val)).FiniteAt Q.κ Q.ρ (Q.s / 2)) :
    let V := (JetKernel.localize p Q.s l).add I.val
    ((G.integration k V).normalize ζ).trim D (k + 1) =
      (I.val.normalize ζ).add ((G.betaKernel k ζ V).trim D (k + 1)) := by
  let L := JetKernel.localize p Q.s l
  intro V
  let B := G.betaKernel k ζ V
  have he : (G.integration k V).normalize ζ = (L.normalize ζ).add ((I.val.normalize ζ).add B) := by
    apply JetKernel.ext_value
    funext n a x
    simp only [V, B, L, JetKernelIntegration.integration, JetKernelIntegration.betaKernel,
      JetKernel.normalize, JetKernel.add, mul_add, add_assoc]
  have hIf : (I.val.normalize ζ).FiniteAt Q.κ Q.ρ (Q.s / 2) :=
    (I.property.1.carry_bound ζ hζ Q.κ Q.ρ Q.s hκ.le Q.rho_pos.le Q.scale_pos).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top I.property.2)
  have hIB := hIf.add hf (half_pos Q.scale_pos).le
  rw [he, JetKernel.trim_add_of_finiteAt (JetKernel.normalize_localize_finiteAt p Q.s l ζ Q.κ Q.ρ _)
    hIB hκ Q.rho_pos (half_pos Q.scale_pos) D (k + 1) hd, JetKernel.trim_normalize_localize,
    I.property.1.trim_add_normalize_eq B ζ Q.κ Q.ρ Q.s hκ Q.rho_pos Q.scale_pos I.property.2 hζ
      hf D (k + 1) hd]
  apply JetKernel.ext_value
  funext n a x
  exact zero_add _

/-- The actual normalized and trimmed reference output is analytic
in the next irrelevant chart along a scalar path. Both ratios and the
input may vary on the disc, with the same one-step reserves as for the
unmarked flow. -/
theorem coefficientRgReferenceTrimmedStep_analytic_of_shellControl
    (D : AdaptedInfraredCutoffData) (k : ℕ) (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (l : ℂ → JetLocalCoefficients)
    (I : ℂ → JetKernelTreeFiniteSpace D.shell.p Q) (z : ℂ → ℕ → ℂ) (ζ : ℂ → ℂ) (c : ℂ)
    {R c₁ cΓ M cR : ℝ} (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hcR : 0 ≤ cR)
    (hgram : 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1 / 4) (hsmall : (c₁ / cΓ) * M ≤ 1)
    (hz : ∀ u ∈ ball c R, AnalyticAt ℂ (fun t => z t k) u ∧ ‖z u k‖ < 1)
    (hζ : ∀ u ∈ ball c R, AnalyticAt ℂ ζ u ∧ ‖ζ u - 1‖ < 1 / 96)
    (hI : AnalyticOnNhd ℂ I (ball c R))
    (hlocal : ∀ u ∈ ball c R, ∀ n a x,
      AnalyticAt ℂ (fun t => (JetKernel.localize D.shell.p Q.s (l t)).value n a x) u)
    (hS : ∀ u ∈ ball c R, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (z u) true k)) Q.κ Q.s c₁ cΓ))
    (htrim : ∀ K : JetKernel D.shell.p,
      (@JetKernel.trim (jetF54SamplingKernel D) _ K D.shell (k + 1)).normAt Q.κ Q.ρ (Q.s / 2) ≤
        ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)
    (hvalid : @JetSamplingKernel.Valid (jetF54SamplingKernel D) D.shell (k + 1)) :
    let V (u : ℂ) := (JetKernel.localize D.shell.p Q.s (l u)).add (I u).val
    let g (u : ℂ) := sourceRGShellPairing D (criticalComplexShells D (z u) true k)
    (∀ u ∈ ball c R, (V u).normAt Q.κ Q.ρ Q.s ≤ ENNReal.ofReal M) →
    ∃ F : ℂ → JetKernelTreeFiniteSpace D.shell.p (jetKernelHalfNormParameters Q),
      AnalyticOnNhd ℂ F (ball c R) ∧
      ∀ u ∈ ball c R, (F u).val = @JetKernel.trim (jetF54SamplingKernel D) _
        (((jetKernelCanonicalIntegration (fun _ => g u)).integration k (V u)).normalize (ζ u))
        D.shell (k + 1) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro V g hV
  have hVcoeff (u : ℂ) (hu : u ∈ ball c R) (n a x) :
      AnalyticAt ℂ (fun t => (V t).value n a x) u := by
    apply (hlocal u hu n a x).add
    rcases n with _ | _ | n
    · have hzero (t : ℂ) : (I t).val.value 0 a x = 0 := (I t).val.support 0 a (by omega) x
      rw [funext hzero]
      exact analyticAt_const
    · have hzero (t : ℂ) : (I t).val.value 1 a x = 0 := (I t).val.support 1 a (by omega) x
      rw [funext hzero]
      exact analyticAt_const
    · exact ((jetKernelChartEvaluation Q n a x).analyticAt (I u)).comp (hI u hu)
  obtain ⟨B, hBa, hB⟩ := coefficientRgReferenceBeta_pretrim_analytic_of_shellControl D k Q
    V z ζ c hκ.le hc₁ hcΓ hM hgram hsmall hz (fun u hu => ⟨(hζ u hu).1, (hζ u hu).2.le⟩)
    hVcoeff hV hS
  let T := coefficientRgPretrimTrim D.shell.p Q hκ D.shell (k + 1) hvalid cR hcR htrim
  let A (u : ℂ) := jetKernelJointCarry D.shell.p Q hκ.le (I u, ζ u)
  have ha : AnalyticOnNhd ℂ A (ball c R) :=
    fun u hu => (jetKernelJointCarry_analyticAt D.shell.p Q hκ.le (I u) (ζ u) (hζ u hu).2).comp
      (f := fun t => (I t, ζ t)) ((hI u hu).prod (hζ u hu).1)
  refine ⟨fun u => A u + T (B u), fun u hu => (ha u hu).add ((T.analyticAt _).comp (hBa u hu)),
    fun u hu => ?_⟩
  change (A u).val.add (T (B u)).val = _
  have hf : (B u).val.pretrimNorm Q.κ Q.ρ Q.s < ⊤ := by
    rw [(B u).val.pretrimNorm_eq_normAt_sqrt_two Q.κ Q.ρ Q.s]
    exact (B u).property
  have hb := (B u).val.finiteAt_half_of_pretrimNorm_lt_top hκ.le Q.scale_pos.le hf
  have hv := hB u hu
  rw [hv] at hb
  rw [show (T (B u)).val = (B u).val.trim D.shell (k + 1) from
      coefficientRgPretrimTrim_val _ _ _ _ _ _ _ _ _ _,
    hv, show (A u).val = (I u).val.normalize (ζ u) from
      jetKernelJointCarry_kernel _ _ _ _ _ (hζ u hu).2]
  exact (referenceTrimmedIntegration_eq _ D.shell k hvalid Q hκ (l u) (I u) (ζ u) (hζ u hu).2.le hb).symm

end TiltedIsing.Impl.RG
