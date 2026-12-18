-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelJointCarry
public import TiltedIsing.Impl.RG.JetKernelSamplingStepSplit
import Mathlib.Tactic

/-! # Signed identification of the joint analytic step

The canonical recursion and Theorem 5.17 [`thm:conditional-renormalized-trees`]. The joint map used
by the Fréchet calculus is the actual normalized and trimmed integration.
All additivity domains are discharged by the concrete bounds.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (D : InfraredShellData) (h : ℕ)
  (hd : JetSamplingKernel.Valid D (h + 1))
  (hgram : 4 * (Real.sqrt cΓ / Q.ρ) ≤ 0.09)
  (cR : ℝ) (hcR : 0 ≤ cR)
  (htrim : ∀ K : JetKernel p, (K.trim D (h + 1)).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

set_option backward.isDefEq.respectTransparency false in
/-- The analytic joint step represents the canonical recursion on its genuine small-input
domain, including independent normalization increments. -/
theorem JetKernelTreeShellControl.jointHistoryStep_kernel
    (ζ : ℂ) (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector) (η : ℂ)
    (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hsmall : (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1) :
    (S.jointHistoryStep Q hκ D (h + 1) hd hgram cR hcR htrim ζ ((I, l), η)).val =
      ((((jetKernelCanonicalIntegration (fun _ => g)).integration h
        ((JetKernel.localize p Q.s (jetFlowLocalDecode l)).add I.val)).normalize
          (ζ + η)).trim D (h + 1)) := by
  let G := jetKernelCanonicalIntegration (fun _ => g)
  let V := jetKernelFlowInputChart p Q (I, l)
  have hVe : V.val = (JetKernel.localize p Q.s (jetFlowLocalDecode l)).add I.val := by
    apply JetKernel.ext_value
    funext n a x
    exact add_comm _ _
  have hV : V.val.normAt Q.κ Q.ρ Q.s = ENNReal.ofReal ‖V‖ :=
    jetKernelFiniteInputSpace_norm_eq Q V
  have hA := S.oneStepEstimate Q.ρ (1 / 96) (ζ + η) Q.rho_pos (by norm_num)
  have hreserve := jetNormalizationReference_reserve cΓ Q.ρ hgram
  have hr : (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1 := by
    have hz := jetSharp_normalization_reserve (ζ + η) hζ.le
    linarith
  have hIf : (I.val.normalize (ζ + η)).FiniteAt Q.κ Q.ρ (Q.s / 2) :=
    (I.property.1.carry_bound (ζ + η) hζ.le Q.κ Q.ρ Q.s hκ.le Q.rho_pos.le
      Q.scale_pos).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top I.property.2)
  have hSf : ((G.selfPart h V.val).normalize (ζ + η)).FiniteAt Q.κ Q.ρ (Q.s / 2) := by
    apply JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le Q.scale_pos.le
    have hb := G.selfPart_pretrimNorm_le_of_oneStepNormEstimate h Q.κ Q.ρ Q.s c₁ cΓ
      jetKernelOneStepSelfConstant (1 / 96) (ζ + η) hA hζ.le hr V.val
    exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top V.property)
  have hBf : ((G.branchingPart h V.val).normalize (ζ + η)).FiniteAt Q.κ Q.ρ (Q.s / 2) := by
    apply JetKernel.finiteAt_half_of_pretrimNorm_lt_top hκ.le Q.scale_pos.le
    exact (G.branchingPart_quadratic_bound_of_oneStepNormEstimate h Q.κ Q.ρ Q.s c₁ cΓ
      jetKernelOneStepSelfConstant (1 / 96) (ζ + η) hA hζ.le hr V.val ‖V‖
      (norm_nonneg _) hV.le (div_pos S.line_pos S.gram_pos).le hsmall).trans_lt
        ENNReal.ofReal_lt_top
  rw [hVe] at hSf hBf
  have he := jetCanonical_trimmed_integration_split (fun _ => g) D h Q.s
    (jetFlowLocalDecode l) I.val (ζ + η) Q.κ Q.ρ I.property.1 hκ Q.rho_pos
    Q.scale_pos hd hIf hSf hBf
  rw [he]
  change (jetKernelJointCarry p Q hκ.le (I, ζ + η)).val.add
    (S.jointHistoryNonlinear Q hκ D (h + 1) hd hgram cR hcR htrim ζ ((I, l), η)).val = _
  rw [jetKernelJointCarry_kernel p Q hκ.le I (ζ + η) hζ,
    S.jointHistoryNonlinear_kernel Q hκ D (h + 1) hd hgram cR hcR htrim
      ζ I l η hζ hsmall]
  have hcomm : I.val.add (JetKernel.localize p Q.s (jetFlowLocalDecode l)) =
      (JetKernel.localize p Q.s (jetFlowLocalDecode l)).add I.val := hVe
  rw [hcomm, jetCanonicalSelfPart_trim_add_local (fun _ => g) 0 Q.s
    (jetFlowLocalDecode l) I.val (ζ + η) D (h + 1)]
  apply JetKernel.ext_value
  funext n a x
  change _ + (_ + _) = (_ + _) + _
  exact (add_assoc _ _ _).symm

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernelTreeShellControl.jointHistoryStep_kernel`

```lean
theorem JetKernelTreeShellControl.jointHistoryStep_kernel
 (ζ : ℂ) (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector) (η : ℂ)
 (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hsmall: (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1):
 (S.jointHistoryStep Q hκ D (h + 1) hd hgram cR hcR htrim ζ ((I, l), η)).val =
 ((((jetKernelCanonicalIntegration (fun _ => g)).integration h
 ((JetKernel.localize p Q.s (jetFlowLocalDecode l)).add I.val)).normalize
 (ζ + η)).trim D (h + 1))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
