-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksSuffixCauchy
public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksBetaAnalytic
import Mathlib.Tactic

/-! # Propagating the actual one-shell insertion
 The first
output path is proved analytic from the physical datum polynomials and
normal envelope. Its increment has boundary bound twice the envelope.
The exact signed statement then propagates its derivative.
-/

public section
open Classical Metric Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- Physical one-shell insertion followed by the actual absolute-scale
suffix. Neither analyticity nor a boundary bound for the insertion is
a hypothesis of this theorem. The remaining flow dependency is exactly
the propagation statement, and the trimming inequality is the proved API. -/
theorem jetPropagatorMark_oneStep_suffix_of_proposition2
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (CMark : ℝ)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (k n : ℕ) (δ : ℝ) :
    let Q := jetPropagatorMarkSuffixQ C D k
    ∀ (A : JetPropagatorMarkSuffixSpace p C D k 0)
      (ginsert δg : JetKernelOneStepPairingData p) (d ε x : ℝ) (ζ : ℂ)
      (S : JetKernelTreeShellControl ginsert Q.κ (2 * Q.s) C.c₁ C.cΓ)
      (T : JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * C.c₁) (d * C.cΓ)),
      0 < d → 0 ≤ x → ζ ≠ 0 → ε ≤ 1 / 96 → ‖ζ - 1‖ ≤ ε →
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * C.cΓ) / Q.ρ) ≤ 1 →
      ∀ V : JetKernel p, V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x →
      ((2 * C.c₁) / (2 * C.cΓ)) * x ≤ 1 → 2 * infraredScale D k ≤ 1 →
      (∀ L : JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
        ENNReal.ofReal C.cR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)) →
      JetFlowProposition2Statement C CMark (fun h => g (k + h))
        (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
        (A.val.add (((jetKernelCanonicalIntegration (fun _ => ginsert.perturb δg 0)).betaKernel 0 ζ V).trim D k))
        n δ (JetPropagatorMarkSuffixSpace p C D k)
        (jetKernelTreeFlowChart p C (jetPropagatorMarkShiftShell D k)) →
      0 ≤ CMark →
      let M := C.cR * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * C.cΓ) / Q.ρ) ^ 2 * x +
        2 * ((2 * C.c₁) / (2 * C.cΓ)) * x ^ 2)
      ‖deriv (fun θ => jetFlowLocalEncode
        (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k
          (A.val.add (((jetKernelCanonicalIntegration (fun _ => ginsert.perturb δg θ)).betaKernel 0 ζ V).trim D k)) n)) 0‖ ≤
        CMark * jetFlowDecay ^ n * (d * (2 * M)) := by
  dsimp only
  intro A ginsert δg d ε x ζ S T hd hx hζ0 hε hζ hreserve V hV hsmall hk htrim hP hC
  let Q := jetPropagatorMarkSuffixQ C D k
  have hcR : 0 ≤ C.cR := by dsimp [JetFlowConstants.cR]; positivity [C.cS_pos, C.mom₁_pos]
  obtain ⟨F, hF, he, hb, _⟩ := jetPropagatorMark_oneStep_analytic Q C.κ_pos ginsert δg
    C.c₁ C.cΓ d ε x ζ S T hd hx hζ0 hε hζ hreserve V hV hsmall D k hk C.cR hcR htrim
  change ℂ → JetPropagatorMarkSuffixSpace p C D k 0 at F
  have h0 : (A + F 0).val = A.val.add
      (((jetKernelCanonicalIntegration (fun _ => ginsert.perturb δg 0)).betaKernel 0 ζ V).trim D k) := by
    change A.val.add (F 0).val = _
    rw [he 0 (by simpa using (inv_pos.mpr hd).le)]
  have hP' : JetFlowProposition2Statement C CMark (fun h => g (k + h))
      (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
      (A + F 0).val n δ (JetPropagatorMarkSuffixSpace p C D k)
      (jetKernelTreeFlowChart p C (jetPropagatorMarkShiftShell D k)) := by
    rw [h0]
    exact hP
  have hderiv := jetPropagatorMark_suffix_from_bounded_output_of_proposition2
    C CMark g D H k n δ d _ hd A F hF hb hP' hC
  have heq : (fun θ => jetFlowLocalEncode
      (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k (A + F θ).val n)) =ᶠ[𝓝 (0 : ℂ)]
      (fun θ => jetFlowLocalEncode
        (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k
          (A.val.add (((jetKernelCanonicalIntegration (fun _ => ginsert.perturb δg θ)).betaKernel 0 ζ V).trim D k)) n)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hd)] with θ hθ
    change _ = _
    have hθ' : ‖θ‖ ≤ d⁻¹ := by simpa using ball_subset_closedBall hθ
    have hh : (A + F θ).val = A.val.add
        (((jetKernelCanonicalIntegration (fun _ => ginsert.perturb δg θ)).betaKernel 0 ζ V).trim D k) := by
      change A.val.add (F θ).val = _
      rw [he θ hθ']
    rw [hh]
  rw [heq.deriv_eq] at hderiv
  exact hderiv

/-- The normally convergent nonlinear envelope is linear in the signed
input norm on the numerical smallness disc. -/
theorem jetPropagatorMark_oneStep_envelope_linear
    (CR Cs τ lam x : ℝ) (hCR : 0 ≤ CR) (hx : 0 ≤ x) (hsmall : lam * x ≤ 1) :
    CR * (4 * Cs * τ ^ 2 * x + 2 * lam * x ^ 2) ≤ CR * (4 * Cs * τ ^ 2 + 2) * x := by
  have hh := mul_le_mul_of_nonneg_right hsmall hx
  calc
    _ ≤ CR * ((4 * Cs * τ ^ 2 + 2) * x) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hCR
    _ = _ := by ring

/-- The source-shaped short-memory bound, linear in the signed input norm.
Here the marked shell precedes the restart, so the scale separation is n+1. -/
theorem jetPropagatorMark_suffix_linear_of_proposition2
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (CMark : ℝ)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (k n : ℕ) (δ : ℝ) :
    let Q := jetPropagatorMarkSuffixQ C D k
    ∀ (A : JetPropagatorMarkSuffixSpace p C D k 0)
      (ginsert δg : JetKernelOneStepPairingData p) (d ε x : ℝ) (ζ : ℂ)
      (S : JetKernelTreeShellControl ginsert Q.κ (2 * Q.s) C.c₁ C.cΓ)
      (T : JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * C.c₁) (d * C.cΓ)),
      0 < d → 0 ≤ x → ζ ≠ 0 → ε ≤ 1 / 96 → ‖ζ - 1‖ ≤ ε →
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * C.cΓ) / Q.ρ) ≤ 1 →
      ∀ V : JetKernel p, V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x →
      ((2 * C.c₁) / (2 * C.cΓ)) * x ≤ 1 → 2 * infraredScale D k ≤ 1 →
      (∀ L : JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
        ENNReal.ofReal C.cR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)) →
      JetFlowProposition2Statement C CMark (fun h => g (k + h))
        (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
        (A.val.add (((jetKernelCanonicalIntegration (fun _ => ginsert.perturb δg 0)).betaKernel 0 ζ V).trim D k))
        n δ (JetPropagatorMarkSuffixSpace p C D k)
        (jetKernelTreeFlowChart p C (jetPropagatorMarkShiftShell D k)) →
      0 ≤ CMark →
      ‖deriv (fun θ => jetFlowLocalEncode
        (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k
          (A.val.add (((jetKernelCanonicalIntegration (fun _ => ginsert.perturb δg θ)).betaKernel 0 ζ V).trim D k)) n)) 0‖ ≤
        (2 * CMark * C.cR * (4 * jetKernelOneStepSelfConstant *
          (Real.sqrt (2 * C.cΓ) / Q.ρ) ^ 2 + 2) / jetFlowDecay) *
          d * jetFlowDecay ^ (n + 1) * x := by
  dsimp only
  intro A ginsert δg d ε x ζ S T hd hx hζ0 hε hζ hreserve V hV hsmall hk htrim hP hC
  let Q := jetPropagatorMarkSuffixQ C D k
  have hcR : 0 ≤ C.cR := by dsimp [JetFlowConstants.cR]; positivity [C.cS_pos, C.mom₁_pos]
  have hb := jetPropagatorMark_oneStep_suffix_of_proposition2 C CMark g D H k n δ
    A ginsert δg d ε x ζ S T hd hx hζ0 hε hζ hreserve V hV hsmall hk htrim hP hC
  dsimp only at hb
  have hM := jetPropagatorMark_oneStep_envelope_linear C.cR jetKernelOneStepSelfConstant
    (Real.sqrt (2 * C.cΓ) / Q.ρ) ((2 * C.c₁) / (2 * C.cΓ)) x hcR hx hsmall
  have hq : 0 < jetFlowDecay := Real.rpow_pos_of_pos (by norm_num) _
  apply hb.trans
  calc
    _ ≤ CMark * jetFlowDecay ^ n * (d * (2 * (C.cR *
        (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * C.cΓ) / Q.ρ) ^ 2 + 2) * x))) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC (pow_nonneg hq.le _))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (by norm_num)) hd.le
    _ = _ := by
      rw [pow_succ]
      field_simp [hq.ne']
      <;> ring

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_oneStep_suffix_of_proposition2`

```lean
theorem jetPropagatorMark_oneStep_suffix_of_proposition2
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants) (CMark: ℝ)
 (g: ℕ → JetKernelOneStepPairingData p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (k n: ℕ) (δ : ℝ):
 let Q := jetPropagatorMarkSuffixQ C D k
 ∀ (A: JetPropagatorMarkSuffixSpace p C D k 0)
 (ginsert δg: JetKernelOneStepPairingData p) (d ε x: ℝ) (ζ : ℂ)
 (S: JetKernelTreeShellControl ginsert Q.κ (2 * Q.s) C.c₁ C.cΓ)
 (T: JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * C.c₁) (d * C.cΓ)),
 0 < d → 0 ≤ x → ζ ≠ 0 → ε ≤ 1 / 96 → ‖ζ - 1‖ ≤ ε →
 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * C.cΓ) / Q.ρ) ≤ 1 →
 ∀ V: JetKernel p, V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x →
 ((2 * C.c₁) / (2 * C.cΓ)) * x ≤ 1 → 2 * infraredScale D k ≤ 1 →
 (∀ L: JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal C.cR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)) →
 JetFlowProposition2Statement C CMark (fun h => g (k + h))
 (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
 (A.val.add (((jetKernelCanonicalIntegration (fun _ => ginsert.perturb δg 0)).betaKernel 0 ζ V).trim D k))
 n δ (JetPropagatorMarkSuffixSpace p C D k)
 (jetKernelTreeFlowChart p C (jetPropagatorMarkShiftShell D k)) →
 0 ≤ CMark →
 let M := C.cR * (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * C.cΓ) / Q.ρ) ^ 2 * x +
 2 * ((2 * C.c₁) / (2 * C.cΓ)) * x ^ 2)
 ‖deriv (fun θ => jetFlowLocalEncode
 (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k
 (A.val.add (((jetKernelCanonicalIntegration (fun _ => ginsert.perturb δg θ)).betaKernel 0 ζ V).trim D k)) n)) 0‖ ≤
 CMark * jetFlowDecay ^ n * (d * (2 * M))
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_oneStep_envelope_linear`

```lean
theorem jetPropagatorMark_oneStep_envelope_linear
 (CR Cs τ lam x: ℝ) (hCR: 0 ≤ CR) (hx: 0 ≤ x) (hsmall: lam * x ≤ 1):
 CR * (4 * Cs * τ ^ 2 * x + 2 * lam * x ^ 2) ≤ CR * (4 * Cs * τ ^ 2 + 2) * x
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_suffix_linear_of_proposition2`

```lean
theorem jetPropagatorMark_suffix_linear_of_proposition2
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants) (CMark: ℝ)
 (g: ℕ → JetKernelOneStepPairingData p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) (k n: ℕ) (δ : ℝ):
 let Q := jetPropagatorMarkSuffixQ C D k
 ∀ (A: JetPropagatorMarkSuffixSpace p C D k 0)
 (ginsert δg: JetKernelOneStepPairingData p) (d ε x: ℝ) (ζ : ℂ)
 (S: JetKernelTreeShellControl ginsert Q.κ (2 * Q.s) C.c₁ C.cΓ)
 (T: JetKernelTreeShellControl δg Q.κ (2 * Q.s) (d * C.c₁) (d * C.cΓ)),
 0 < d → 0 ≤ x → ζ ≠ 0 → ε ≤ 1 / 96 → ‖ζ - 1‖ ≤ ε →
 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * C.cΓ) / Q.ρ) ≤ 1 →
 ∀ V: JetKernel p, V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x →
 ((2 * C.c₁) / (2 * C.cΓ)) * x ≤ 1 → 2 * infraredScale D k ≤ 1 →
 (∀ L: JetKernel p, (L.trim D k).normAt Q.κ Q.ρ Q.s ≤
 ENNReal.ofReal C.cR * L.pretrimNorm Q.κ Q.ρ (2 * Q.s)) →
 JetFlowProposition2Statement C CMark (fun h => g (k + h))
 (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k)
 (A.val.add (((jetKernelCanonicalIntegration (fun _ => ginsert.perturb δg 0)).betaKernel 0 ζ V).trim D k))
 n δ (JetPropagatorMarkSuffixSpace p C D k)
 (jetKernelTreeFlowChart p C (jetPropagatorMarkShiftShell D k)) →
 0 ≤ CMark →
 ‖deriv (fun θ => jetFlowLocalEncode
 (jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k
 (A.val.add (((jetKernelCanonicalIntegration (fun _ => ginsert.perturb δg θ)).betaKernel 0 ζ V).trim D k)) n)) 0‖ ≤
 (2 * CMark * C.cR * (4 * jetKernelOneStepSelfConstant *
 (Real.sqrt (2 * C.cΓ) / Q.ρ) ^ 2 + 2) / jetFlowDecay) *
 d * jetFlowDecay ^ (n + 1) * x
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
