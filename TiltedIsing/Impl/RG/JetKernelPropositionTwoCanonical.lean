-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelHistorySecondBound
public import TiltedIsing.Impl.RG.JetKernelHistoryBetaLocal
public import TiltedIsing.Impl.RG.JetKernelHistoryBetaDifferences
public import TiltedIsing.Impl.RG.JetKernelHistoryClosedDifferences
public import TiltedIsing.Impl.RG.JetKernelHistoryPhysicalInputNorms
public import TiltedIsing.Impl.RG.JetKernelHistoryLocalIdentification
public import TiltedIsing.Impl.RG.JetKernelHistoryCentering
import Mathlib.Tactic

/-! # Assembly on the canonical chart

Theorem 5.17 [`thm:conditional-renormalized-trees`]. All derivatives are those of
the actual finite flow on a neighborhood of the prescribed history.
-/

public section
open Classical Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))

variable (hread : ∀ K : JetKernel p, K.FiniteAt C.κ C.ρ (infraredScale D j / 2) →
    ENNReal.ofReal ((K.localReadout (infraredScale D j / 2)).magnitude : ℝ) ≤
      ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ (infraredScale D j / 2))

include bounds S hd htrim hread

set_option backward.isDefEq.respectTransparency false in
/-- Exact statement on the entire canonical carrier. The
scalar majorizations only choose a common constant before the history. -/
theorem jetFlow_propositionTwo_canonical_of_initial_bound
    (CMark : ℝ)
    (hβ : C.calculusBetaConstant ≤ CMark)
    (hβδ : 3 * C.cS * C.calculusBetaConstant ≤ CMark)
    (hself : C.CL * C.ρ⁻¹ ^ 2 * jetKernelSelfConstant C.cΓ C.ρ * C.CLoc ≤ CMark)
    (hsecond : C.calculusSecondConstant * C.calculusMarkConstant ^ 2 / (1 - jetFlowDecay) ≤ CMark)
    (V₀ : JetKernel p) (I₀ : JetKernelTreeFlowSpace p C D 0)
    (hI₀ : I₀.val = V₀.trim D 0) (δ : ℝ) (hδ : 0 ≤ δ) (hδC : δ ≤ C.ε₀)
    (hIδ : ‖I₀‖ ≤ 3 * C.cS * δ)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀) :
    JetFlowProposition2StatementWithSampling C CMark g D H V₀ j δ
      (JetKernelTreeFlowSpace p C D) (jetKernelTreeFlowChart p C D) := by
  let F₀ := jetKernelFiniteHistoryMap C g D H j S hd htrim (j + 1) le_rfl
  let B₀ := jetKernelFiniteHistoryBetaMap C g D H j S hd htrim hread
  let c : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j := (I₀, 0)
  let F := fun x => F₀ (c + x)
  let B := fun x => B₀ (c + x)
  have hI : ‖I₀‖ ≤ 3 * C.cS * C.ε₀ :=
    hIδ.trans (mul_le_mul_of_nonneg_left hδC (by positivity [C.cS_pos]))
  have ctl := jetKernelHistoryJetControl_of_admissible C bounds g D H j S hd htrim I₀ hI hlocal hζ
  have hFa : AnalyticAt ℂ F 0 := (ctl.trajectory_analytic (j + 1) le_rfl).comp_of_eq
    (analyticAt_const.add analyticAt_id) (add_zero c)
  have hBa : AnalyticAt ℂ B 0 :=
    (jetKernelFiniteHistoryBetaMap_analyticAt_admissible C bounds g D H j S hd htrim hread I₀ hI hlocal hζ).comp_of_eq
      (analyticAt_const.add analyticAt_id) (add_zero c)
  have hFder (v) : fderiv ℂ F 0 v = fderiv ℂ F₀ c v := by
    simpa only [add_zero] using jetFderiv_center F₀ c 0 v
  have hBder (v) : fderiv ℂ B 0 v = fderiv ℂ B₀ c v := by
    simpa only [add_zero] using jetFderiv_center B₀ c 0 v
  have h0I : ‖(0 : JetKernelTreeFlowSpace p C D 0)‖ ≤ 3 * C.cS * C.ε₀ := by
    simp only [norm_zero]; positivity [C.cS_pos, C.epsilon_pos]
  have hd0 := (jetKernelFiniteHistoryDomain_eventually C bounds g D H j S hd htrim
    (0 : JetKernelTreeFlowSpace p C D 0) h0I hlocal hζ).self_of_nhds
  have hD := jetKernelFiniteHistoryDomain_eventually C bounds g D H j S hd htrim I₀ hI hlocal hζ
  have ht : Tendsto (fun x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j => c + x)
      (𝓝 0) (𝓝 c) := by
    have hc : Continuous (fun x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j => c + x) :=
      continuous_const.add continuous_id
    simpa only [add_zero] using hc.continuousAt (x := 0) |>.tendsto
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (ht.eventually hD)
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hcR0 : 0 ≤ C.cR := (by norm_num : (0 : ℝ) ≤ 1).trans bounds.cR_ge_one
  have hCs0 : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  refine ⟨I₀, hI₀, F, B, ⟨r, hr, ?_⟩, hFa.differentiableAt, hBa.differentiableAt,
    hFa.fderiv.differentiableAt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hdx := hball (y := x) (by simpa only [dist_zero_right] using hx)
    have hf := jetKernelFiniteHistoryMap_kernel_of_domain C g D H j S hd htrim (c + x) hdx (j + 1) le_rfl
    have hb := jetKernelFiniteHistoryBetaMap_eq_of_domain C g D H j S hd htrim hread (c + x) hdx
    simpa only [F, B, F₀, B₀, c, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, zero_add, jetKernelTreeFlowChart, jetKernelTreeNormedChart] using And.intro hf hb
  · intro v
    rw [hFder]
    exact jetKernelFiniteHistoryMap_fderiv_initial_bound_of_control C bounds g D H j S hd htrim I₀ ctl v (j + 1) le_rfl
  · intro v
    rw [hBder]
    exact (jetKernelFiniteHistoryBetaMap_fderiv_initial_bound C bounds g D H j S hd htrim hread I₀ hI hlocal hζ v).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβ (pow_nonneg hq _)) (norm_nonneg _))
  · change ‖F₀ (c + 0) - F₀ (c + (-I₀, 0))‖ ≤ _
    have hz : c + (-I₀, 0) = 0 := by simp [c]
    rw [add_zero, hz]
    exact (jetKernelFiniteHistoryMap_initial_difference_closed C bounds g D H j S hd htrim I₀ 0 hI h0I hlocal hζ
      (j + 1) le_rfl).trans (by simpa only [sub_zero] using mul_le_mul_of_nonneg_left hIδ (pow_nonneg hq _))
  · change (F₀ (c + (-I₀, 0))).val = _
    have hz : c + (-I₀, 0) = 0 := by simp [c]
    rw [hz]
    simpa only [F₀, B₀, Prod.fst_zero, Prod.snd_zero, jetFlowHistoryAdd_zero, show ((0 : JetKernelTreeFlowSpace p C D 0).val) = JetKernel.zero p from rfl] using
      jetKernelFiniteHistoryMap_kernel_of_domain C g D H j S hd htrim 0 hd0 (j + 1) le_rfl
  · change ‖B₀ (c + 0) - B₀ (c + (-I₀, 0))‖ ≤ _
    have hz : c + (-I₀, 0) = 0 := by simp [c]
    rw [add_zero, hz]
    have hb := jetKernelFiniteHistoryBetaMap_initial_difference_closed C bounds g D H j S hd htrim hread
      I₀ 0 hI h0I hlocal hζ
    simp only [sub_zero] at hb
    apply hb.trans
    have hb0 := jetFlowConstants_calculusBetaConstant_nonneg C
    calc
      _ ≤ (C.calculusBetaConstant * jetFlowDecay ^ j) * (3 * C.cS * δ) :=
        mul_le_mul_of_nonneg_left hIδ (mul_nonneg hb0 (pow_nonneg hq _))
      _ = (3 * C.cS * C.calculusBetaConstant) * δ * jetFlowDecay ^ j := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hβδ hδ) (pow_nonneg hq _)
  · change B₀ (c + (-I₀, 0)) = _
    have hz : c + (-I₀, 0) = 0 := by simp [c]
    rw [hz]
    simpa only [F₀, B₀, Prod.fst_zero, Prod.snd_zero, jetFlowHistoryAdd_zero, show ((0 : JetKernelTreeFlowSpace p C D 0).val) = JetKernel.zero p from rfl] using
      jetKernelFiniteHistoryBetaMap_eq_of_domain C g D H j S hd htrim hread 0 hd0
  · intro k M
    rw [hFder]
    have hb := ENNReal.ofReal_le_ofReal
      (jetKernelFiniteHistoryMap_fderiv_local_bound C bounds g D H j S hd htrim I₀ hI hlocal hζ k M)
    have hn := jetKernelHistoryStagePoint_input_norm_eq C bounds g D H j S hd htrim V₀ I₀ hI₀ hI hlocal hζ k (by omega)
    have hm := jetKernelLocalInput_norm_eq (p := p) C D M k
    rw [show jetFlowDecay ^ (j - k.val) * (C.cR * (4 * (C.c₁ / C.cΓ) *
      ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D k)
        (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ k (by omega)).1‖) *
          ‖jetKernelLocalInput p (jetKernelTreeFlowNormParameters C D k) M‖) =
      (jetFlowDecay ^ (j - k.val) * 4 * C.cR * (C.c₁ / C.cΓ)) *
        ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D k)
          (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ k (by omega)).1‖ *
            ‖jetKernelLocalInput p (jetKernelTreeFlowNormParameters C D k) M‖ by ring,
      ENNReal.ofReal_mul (by positivity [C.c₁_pos, C.cΓ_pos]),
      ENNReal.ofReal_mul (by positivity [C.c₁_pos, C.cΓ_pos]), hn, hm] at hb
    exact hb
  · intro k M
    rw [hBder]
    have hb := ENNReal.ofReal_le_ofReal
      (jetKernelFiniteHistoryBetaMap_fderiv_local_bound C bounds g D H j S hd htrim hread I₀ hI hlocal hζ k M)
    have hn := jetKernelHistoryStagePoint_input_norm_eq C bounds g D H j S hd htrim V₀ I₀ hI₀ hI hlocal hζ k (by omega)
    have hm := jetKernelLocalInput_norm_eq (p := p) C D M k
    have hcoef : 0 ≤ jetFlowDecay ^ (j - k.val) * C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ) := by positivity [C.CL_pos, C.c₁_pos, C.cΓ_pos]
    have hmain : 0 ≤ jetFlowDecay ^ (j - k.val) * C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ) *
      ‖jetKernelFlowInputChart p (jetKernelTreeFlowNormParameters C D k)
        (jetKernelHistoryStagePoint C g D H j S hd htrim I₀ k (by omega)).1‖ *
          ‖jetKernelLocalInput p (jetKernelTreeFlowNormParameters C D k) M‖ := by positivity
    have htail : 0 ≤ if k.val = j then C.CL * C.ρ⁻¹ ^ 2 * jetKernelSelfConstant C.cΓ C.ρ * C.CLoc * ‖M‖ else 0 := by
      split_ifs
      · unfold jetKernelSelfConstant JetFlowConstants.CLoc
        positivity [C.CL_pos]
      · exact le_rfl
    rw [ENNReal.ofReal_add hmain htail] at hb
    rw [ENNReal.ofReal_mul (mul_nonneg hcoef (norm_nonneg _)), ENNReal.ofReal_mul hcoef, hn, hm] at hb
    apply hb.trans
    apply add_le_add le_rfl
    by_cases hk : k.val = j
    · rw [if_pos hk, if_pos hk]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hself (norm_nonneg _))
    · simp only [if_neg hk, ENNReal.ofReal_zero, le_refl]
  · intro k l v w
    change ‖fderiv ℂ (fderiv ℂ (fun x => F₀ (c + x))) 0 _ _‖ ≤ _
    rw [jetSecondDerivative_center, add_zero]
    exact (jetKernelFiniteHistoryMap_secondDerivative_bound C bounds g D H j S hd htrim I₀ hI hlocal hζ k l v w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsecond (pow_nonneg hq _)) (norm_nonneg _)) (norm_nonneg _))

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetFlow_propositionTwo_canonical_of_initial_bound`

```lean
theorem jetFlow_propositionTwo_canonical_of_initial_bound
 (CMark: ℝ)
 (hβ : C.calculusBetaConstant ≤ CMark)
 (hβδ : 3 * C.cS * C.calculusBetaConstant ≤ CMark)
 (hself: C.CL * C.ρ⁻¹ ^ 2 * jetKernelSelfConstant C.cΓ C.ρ * C.CLoc ≤ CMark)
 (hsecond: C.calculusSecondConstant * C.calculusMarkConstant ^ 2 / (1 - jetFlowDecay) ≤ CMark)
 (V₀ : JetKernel p) (I₀ : JetKernelTreeFlowSpace p C D 0)
 (hI₀ : I₀.val = V₀.trim D 0) (δ : ℝ) (hδ : 0 ≤ δ) (hδC: δ ≤ C.ε₀)
 (hIδ : ‖I₀‖ ≤ 3 * C.cS * δ)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀):
 JetFlowProposition2StatementWithSampling C CMark g D H V₀ j δ
 (JetKernelTreeFlowSpace p C D) (jetKernelTreeFlowChart p C D)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
