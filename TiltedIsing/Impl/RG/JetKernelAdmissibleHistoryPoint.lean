-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelUniformHistoryStep
import Mathlib.Tactic

/-! # Closed admissible history points

Theorem 5.17 [`thm:conditional-renormalized-trees`]. History bounds in the
source are non-strict. The one-step reserves nevertheless give genuine
analytic neighborhoods of every such point.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- A zero history increment preserves every prescribed coordinate. -/
theorem jetFlowHistoryAdd_zero (H : JetKernelPrescribedHistory) (j : ℕ) :
    jetFlowHistoryAdd H j 0 = H := by
  cases H with
  | mk l ζ =>
    unfold jetFlowHistoryAdd
    congr 1
    · funext h
      split_ifs <;> simp [jetFlowLocalDecode, jetFlowLocalEncode]
    · funext h
      split_ifs <;> simp

/-- The actual trajectory at a closed admissible history has an analytic
chart neighborhood, the uniform irrelevant-state bound, and the strict
full-input reserve at every controlled scale. -/
theorem jetKernelFiniteHistoryMap_admissible_point
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (j : ℕ)
    (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
    (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
    (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
    (I : JetKernelTreeFlowSpace p C D 0) (hI : ‖I‖ ≤ 3 * C.cS * C.ε₀)
    (hlocal : ∀ h, h ≤ j → ((H.localCoefficients h).magnitude : ℝ) ≤ C.ε₀)
    (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀) :
    (∀ h, h ≤ j →
      ((JetKernel.localize p (infraredScale D h) (H.localCoefficients h)).add
        (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I.val h)).normAt
          C.κ C.ρ (infraredScale D h) ≤ ENNReal.ofReal C.inputRadius) ∧
    (∀ h (hh : h ≤ j + 1),
      (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (I, 0)).val =
        jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I.val h ∧
      AnalyticAt ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh) (I, 0) ∧
      ‖jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (I, 0)‖ ≤ C.calculusFlowRadius) := by
  have hs := jetFlowConstants_inputRadius_small C bounds.cR_ge_one
  have hN0 : 0 ≤ C.inputRadius := by
    have hh := jetFlowConstants_input_norm_radius C 0 0 (by norm_num) C.epsilon_pos.le
      (by norm_num) (by simp) 0
    simpa using hh
  have hq0 : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hq1 : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hR : 0 ≤ C.cR := (by norm_num : (0 : ℝ) ≤ 1).trans bounds.cR_ge_one
  have hC₁ : 0 ≤ C.C₁ := by unfold JetFlowConstants.C₁; positivity [C.c₁_pos, C.cΓ_pos]
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hflow := jetFlowFrom_norm_bound_of_shellControl C g D H I.val j C.ε₀ ‖I‖ C.epsilon_pos.le
    le_rfl (norm_nonneg _) hI I.property.1 (by exact (ENNReal.ofReal_toReal I.property.2.ne).ge)
    S hd htrim hζ hlocal hs.le
  have hinput (h : ℕ) (hh : h ≤ j) :
      ((JetKernel.localize p (infraredScale D h) (H.localCoefficients h)).add
        (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I.val h)).normAt
          C.κ C.ρ (infraredScale D h) ≤ ENNReal.ofReal C.inputRadius := by
    have hscale : 0 < infraredScale D h := div_pos D.dStar.property (by positivity)
    apply (JetKernel.add_normAt_le _ _ _ _ _ hscale.le).trans
    apply (add_le_add
      ((JetKernel.localize_normAt_le p C.κ C.ρ _ hscale _).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hlocal h hh) hL)))
      (hflow h (by omega))).trans
    change ENNReal.ofReal (C.CLoc * C.ε₀) +
      ENNReal.ofReal (jetFlowDecay ^ h * ‖I‖ + C.C₁ * (C.CLoc * C.ε₀) ^ 2) ≤ _
    rw [← ENNReal.ofReal_add (by positivity [C.epsilon_pos]) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [add_assoc] using jetFlowConstants_input_norm_radius C C.ε₀ ‖I‖
      C.epsilon_pos.le le_rfl (norm_nonneg _) hI h
  have hζx (a : Fin (j + 1)) : ‖H.normalization a + ((0 : Fin (j + 1) → JetFlowLocalVector × ℂ) a).2 - 1‖ < 1 / 96 := by
    have hh := (hζ a (by omega)).trans bounds.radius_le
    simp only [Pi.zero_apply, Prod.snd_zero, add_zero]
    linarith
  have hinputx := hinput
  have hmodel := jetKernelFiniteHistoryMap_kernel_of_input_bound C g D H j S hd htrim (I, 0)
    C.inputRadius hN0 hs.le hζx (by simpa only [jetFlowHistoryAdd_zero] using hinputx)
  have hana := jetKernelFiniteHistoryMap_analyticAt_of_input_bound C g D H j S hd htrim (I, 0)
    C.inputRadius hN0 hs hζx (by simpa only [jetFlowHistoryAdd_zero] using hinputx)
  refine ⟨hinput, ?_⟩
  intro h hh
  have he := hmodel h hh
  simp only [jetFlowHistoryAdd_zero] at he
  refine ⟨he, hana h hh, ?_⟩
  have hn : ‖jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (I, 0)‖ ≤
      jetFlowDecay ^ h * ‖I‖ + C.C₁ * (C.CLoc * C.ε₀) ^ 2 := by
    change ((jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (I, 0)).val.normAt
      C.κ C.ρ (infraredScale D h)).toReal ≤ _
    rw [he]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hflow h hh)
  apply hn.trans
  exact add_le_add ((mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1.le (n := h)) (norm_nonneg I)).trans
    (by simpa only [one_mul] using hI)) le_rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetFlowHistoryAdd_zero`

```lean
theorem jetFlowHistoryAdd_zero (H: JetKernelPrescribedHistory) (j: ℕ):
 jetFlowHistoryAdd H j 0 = H
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetKernelFiniteHistoryMap_admissible_point`

```lean
theorem jetKernelFiniteHistoryMap_admissible_point
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants) (bounds: JetFlowCalculusBounds C)
 (g: ℕ → JetKernelOneStepPairingData p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (j: ℕ)
 (S: ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
 (hd: ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
 (htrim: ∀ h, h ≤ j → ∀ K: JetKernel p,
 (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
 ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
 (I: JetKernelTreeFlowSpace p C D 0) (hI: ‖I‖ ≤ 3 * C.cS * C.ε₀)
 (hlocal: ∀ h, h ≤ j → ((H.localCoefficients h).magnitude: ℝ) ≤ C.ε₀)
 (hζ : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ C.ε₀):
 (∀ h, h ≤ j →
 ((JetKernel.localize p (infraredScale D h) (H.localCoefficients h)).add
 (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I.val h)).normAt
 C.κ C.ρ (infraredScale D h) ≤ ENNReal.ofReal C.inputRadius) ∧
 (∀ h (hh: h ≤ j + 1),
 (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (I, 0)).val =
 jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D H I.val h ∧
 AnalyticAt ℂ (jetKernelFiniteHistoryMap C g D H j S hd htrim h hh) (I, 0) ∧
 ‖jetKernelFiniteHistoryMap C g D H j S hd htrim h hh (I, 0)‖ ≤ C.calculusFlowRadius)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
