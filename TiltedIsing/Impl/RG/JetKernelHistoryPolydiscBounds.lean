-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelFiniteHistoryMaps
import Mathlib.Tactic

/-! # Closing the full-input domains on the prescribed-history polydisc

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The actual flow norm bound
places every input to the analytic one-step series in one common ball.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The record's nonlinear reserve provides strict branching smallness
whenever the chosen trimming constant is at least one. -/
theorem jetFlowConstants_inputRadius_small (C : JetFlowConstants) (hcR : 1 ≤ C.cR) :
    (C.c₁ / C.cΓ) * C.inputRadius < 1 := by
  have hq : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq₀ : 0 ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hR : 0 ≤ C.inputRadius := by
    have hh := jetFlowConstants_input_norm_radius C 0 0 (by norm_num) C.epsilon_pos.le
      (by norm_num) (by simp) 0
    simpa using hh
  have hlam : 0 ≤ C.c₁ / C.cΓ := (div_pos C.c₁_pos C.cΓ_pos).le
  have hb := C.nonlinear_reserve
  change 8 * C.cR * (C.c₁ / C.cΓ) *
    (C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2 * C.ε₀) * C.ε₀ ≤
    (jetFlowDecay - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 2 at hb
  have hm := mul_le_mul_of_nonneg_right hcR (mul_nonneg hlam hR)
  dsimp only [JetFlowConstants.inputRadius] at hm ⊢
  nlinarith only [hb, hm, hq, hq₀]

/-- Actual independently initialized kernels stay in the common input
ball throughout every history in the open polydisc. -/
theorem jetFlow_polydisc_bounds
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (j : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hεC : ε ≤ C.ε₀)
    (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
    (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
    (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
    (hbranch : (C.c₁ / C.cΓ) * C.inputRadius ≤ 1)
    (x : JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j)
    (hx : x ∈ jetFlowAnalyticPolydisc C H j ε) :
    (∀ h, h ≤ j + 1 →
      (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
        x.1.val h).normAt C.κ C.ρ (infraredScale D h) ≤
          ENNReal.ofReal (jetFlowDecay ^ h * ‖x.1‖ + C.C₁ * (C.CLoc * ε) ^ 2)) ∧
    (∀ h, h ≤ j →
      ((JetKernel.localize p (infraredScale D h)
        ((jetFlowHistoryAdd H j x.2).localCoefficients h)).add
          (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
            x.1.val h)).normAt C.κ C.ρ (infraredScale D h) ≤ ENNReal.ofReal C.inputRadius) := by
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hcR : 0 ≤ C.cR := by unfold JetFlowConstants.cR; positivity [C.cS_pos, C.mom₁_pos]
  have hq : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq0 : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hC₁ : 0 ≤ C.C₁ := by unfold JetFlowConstants.C₁; positivity [C.c₁_pos, C.cΓ_pos]
  have hloc (h : ℕ) (hh : h ≤ j) :
      (((jetFlowHistoryAdd H j x.2).localCoefficients h).magnitude : ℝ) ≤ ε := by
    simp only [jetFlowHistoryAdd, dif_pos (show h < j + 1 by omega)]
    exact (jetFlowLocalDecode_magnitude_le_norm _).trans (hx.2 ⟨h, by omega⟩).1.le
  have hζ (h : ℕ) (hh : h ≤ j) :
      ‖(jetFlowHistoryAdd H j x.2).normalization h - 1‖ ≤ ε := by
    simpa only [jetFlowHistoryAdd, dif_pos (show h < j + 1 by omega)] using
      (hx.2 ⟨h, by omega⟩).2.le
  have hnorm := jetFlowFrom_norm_bound_of_shellControl C g D (jetFlowHistoryAdd H j x.2)
    x.1.val j ε ‖x.1‖ hε hεC (norm_nonneg _) hx.1.le x.1.property.1
    (by exact (ENNReal.ofReal_toReal x.1.property.2.ne).ge) S hd htrim hζ hloc hbranch
  refine ⟨hnorm, ?_⟩
  intro h hh
  have hs : 0 < infraredScale D h := div_pos D.dStar.property (by positivity)
  apply (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans
  apply (add_le_add
    ((JetKernel.localize_normAt_le p C.κ C.ρ _ hs _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hloc h hh) hL)))
    (hnorm h (by omega))).trans
  change ENNReal.ofReal (C.CLoc * ε) +
    ENNReal.ofReal (jetFlowDecay ^ h * ‖x.1‖ + C.C₁ * (C.CLoc * ε) ^ 2) ≤ _
  rw [← ENNReal.ofReal_add (mul_nonneg hL hε) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [add_assoc] using
    jetFlowConstants_input_norm_radius C ε ‖x.1‖ hε hεC (norm_nonneg _) hx.1.le h

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetFlowConstants_inputRadius_small`

```lean
theorem jetFlowConstants_inputRadius_small (C: JetFlowConstants) (hcR: 1 ≤ C.cR):
 (C.c₁ / C.cΓ) * C.inputRadius < 1
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetFlow_polydisc_bounds`

```lean
theorem jetFlow_polydisc_bounds
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants)
 (g: ℕ → JetKernelOneStepPairingData p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (j: ℕ) (ε : ℝ) (hε : 0 ≤ ε) (hεC: ε ≤ C.ε₀)
 (S: ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
 (hd: ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
 (htrim: ∀ h, h ≤ j → ∀ K: JetKernel p,
 (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
 ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
 (hbranch: (C.c₁ / C.cΓ) * C.inputRadius ≤ 1)
 (x: JetFlowVariables (JetKernelTreeFlowSpace p C D 0) j)
 (hx: x ∈ jetFlowAnalyticPolydisc C H j ε):
 (∀ h, h ≤ j + 1 →
 (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
 x.1.val h).normAt C.κ C.ρ (infraredScale D h) ≤
 ENNReal.ofReal (jetFlowDecay ^ h * ‖x.1‖ + C.C₁ * (C.CLoc * ε) ^ 2)) ∧
 (∀ h, h ≤ j →
 ((JetKernel.localize p (infraredScale D h)
 ((jetFlowHistoryAdd H j x.2).localCoefficients h)).add
 (jetFlowFromWithSampling (jetKernelCanonicalIntegration g) D (jetFlowHistoryAdd H j x.2)
 x.1.val h)).normAt C.κ C.ρ (infraredScale D h) ≤ ENNReal.ofReal C.inputRadius)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
