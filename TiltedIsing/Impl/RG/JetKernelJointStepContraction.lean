-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelJointStepIdentification
public import TiltedIsing.Impl.RG.JetKernelStepLipschitz
import Mathlib.Tactic

/-! # Initial-input contraction of the joint analytic step

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The joint step
agrees with the fixed-normalization Fréchet realization on its actual
domain, so its initial-input differences have the sharp contraction.
-/

public section
open Classical Metric
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
  (hgram : 4 * (Real.sqrt cΓ / Q.ρ) ≤ 0.09)
  (cR : ℝ) (hcR : 0 < cR)
  (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed value of the normalization coordinate, the joint map
is the exact fixed-normalization carry-plus-nonlinear map. -/
theorem JetKernelTreeShellControl.jointHistoryStep_eq_fixed
    (ζ η : ℂ) (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hr : (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (I : JetKernelTreeFiniteSpace p Q) (l : JetFlowLocalVector)
    (hsmall : (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1) :
    S.jointHistoryStep Q hκ D k hd hgram cR hcR.le htrim ζ ((I, l), η) =
      jetKernelFixedCarry p Q hκ.le (ζ + η) hζ.le I +
        S.nonlinearMap Q hκ D k hd (1 / 96) (ζ + η) (by norm_num) hζ.le hr cR hcR.le htrim
          (jetKernelIrrelevantInput p Q I + jetKernelLocalInput p Q l) := by
  apply Subtype.ext
  change (jetKernelJointCarry p Q hκ.le (I, ζ + η)).val.add
    (S.jointHistoryNonlinear Q hκ D k hd hgram cR hcR.le htrim ζ ((I, l), η)).val = _
  rw [jetKernelJointCarry_kernel p Q hκ.le I (ζ + η) hζ,
    S.jointHistoryNonlinear_kernel Q hκ D k hd hgram cR hcR.le htrim ζ I l η hζ hsmall]
  change _ = (I.val.normalize (ζ + η)).add
    (S.nonlinearMap Q hκ D k hd (1 / 96) (ζ + η) (by norm_num) hζ.le hr cR hcR.le htrim
      (jetKernelIrrelevantInput p Q I + jetKernelLocalInput p Q l)).val
  have hs : (c₁ / cΓ) * ‖jetKernelIrrelevantInput p Q I + jetKernelLocalInput p Q l‖ ≤ 1 := hsmall
  rw [S.nonlinearMap_kernel Q hκ D k hd (1 / 96) (ζ + η) (by norm_num) hζ.le hr
    cR hcR.le htrim (jetKernelIrrelevantInput p Q I + jetKernelLocalInput p Q l) hs]
  rfl

/-- Integrating the fixed-normalization derivative controls differences
of the actual joint step, with no estimate on its local-variable norm
being mistaken for the irrelevant contraction rate. -/
theorem JetKernelTreeShellControl.jointHistoryStep_lipschitz_of_input_bound
    (ζ η : ℂ) (hζ : ‖ζ + η - 1‖ < 1 / 96)
    (hr : (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (l : JetFlowLocalVector) (R N q : ℝ)
    (hsmall : (c₁ / cΓ) * N ≤ 1)
    (hrate : (2 : ℝ) ^ (-(15 / 16 : ℝ)) +
      cR * (jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) * N) ≤ q)
    (hinput : ∀ K : JetKernelTreeFiniteSpace p Q, K ∈ closedBall 0 R →
      ‖jetKernelFlowInputChart p Q (K, l)‖ ≤ N)
    (I J : JetKernelTreeFiniteSpace p Q) (hI : ‖I‖ ≤ R) (hJ : ‖J‖ ≤ R) :
    ‖S.jointHistoryStep Q hκ D k hd hgram cR hcR.le htrim ζ ((I, l), η) -
      S.jointHistoryStep Q hκ D k hd hgram cR hcR.le htrim ζ ((J, l), η)‖ ≤ q * ‖I - J‖ := by
  have hlam : 0 ≤ c₁ / cΓ := (div_pos S.line_pos S.gram_pos).le
  have hs (K : JetKernelTreeFiniteSpace p Q) (hK : ‖K‖ ≤ R) :
      (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (K, l)‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hinput K (by simpa using hK)) hlam).trans hsmall
  rw [S.jointHistoryStep_eq_fixed Q hκ D k hd hgram cR hcR htrim ζ η hζ hr I l (hs I hI),
    S.jointHistoryStep_eq_fixed Q hκ D k hd hgram cR hcR htrim ζ η hζ hr J l (hs J hJ)]
  exact S.fixedIrrelevantStep_lipschitz_of_input_bound Q hκ D k hd (ζ + η) hζ.le hr
    cR hcR htrim l R N q hsmall hrate hinput I J hI hJ

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernelTreeShellControl.jointHistoryStep_eq_fixed`

```lean
theorem JetKernelTreeShellControl.jointHistoryStep_eq_fixed
 (ζ η : ℂ) (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hr: (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
 (I: JetKernelTreeFiniteSpace p Q) (l: JetFlowLocalVector)
 (hsmall: (c₁ / cΓ) * ‖jetKernelFlowInputChart p Q (I, l)‖ ≤ 1):
 S.jointHistoryStep Q hκ D k hd hgram cR hcR.le htrim ζ ((I, l), η) =
 jetKernelFixedCarry p Q hκ.le (ζ + η) hζ.le I +
 S.nonlinearMap Q hκ D k hd (1 / 96) (ζ + η) (by norm_num) hζ.le hr cR hcR.le htrim
 (jetKernelIrrelevantInput p Q I + jetKernelLocalInput p Q l)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernelTreeShellControl.jointHistoryStep_lipschitz_of_input_bound`

```lean
theorem JetKernelTreeShellControl.jointHistoryStep_lipschitz_of_input_bound
 (ζ η : ℂ) (hζ : ‖ζ + η - 1‖ < 1 / 96)
 (hr: (2 * ‖ζ + η‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
 (l: JetFlowLocalVector) (R N q: ℝ)
 (hsmall: (c₁ / cΓ) * N ≤ 1)
 (hrate: (2 : ℝ) ^ (-(15 / 16 : ℝ)) +
 cR * (jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) * N) ≤ q)
 (hinput: ∀ K: JetKernelTreeFiniteSpace p Q, K ∈ closedBall 0 R →
 ‖jetKernelFlowInputChart p Q (K, l)‖ ≤ N)
 (I J: JetKernelTreeFiniteSpace p Q) (hI: ‖I‖ ≤ R) (hJ: ‖J‖ ≤ R):
 ‖S.jointHistoryStep Q hκ D k hd hgram cR hcR.le htrim ζ ((I, l), η) -
 S.jointHistoryStep Q hκ D k hd hgram cR hcR.le htrim ζ ((J, l), η)‖ ≤ q * ‖I - J‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
