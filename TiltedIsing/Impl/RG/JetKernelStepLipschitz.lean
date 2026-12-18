-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelStepDerivativeRate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Initial-input contraction for the concrete one-step map

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
The derivative estimate is integrated on the actual convex irrelevant
ball; it applies uniformly to finite-degree/range approximations.
-/

public section
open Classical Metric
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
  (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96)
  (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
  (cR : ℝ) (hcR : 0 < cR)
  (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

/-- The fixed-normalization concrete step contracts initial irrelevant
differences whenever its proved derivative rate is bounded by q. -/
theorem JetKernelTreeShellControl.fixedIrrelevantStep_lipschitz_of_input_bound
    (l : JetFlowLocalVector) (R N q : ℝ)
    (hsmall : (c₁ / cΓ) * N ≤ 1)
    (hrate : (2 : ℝ) ^ (-(15 / 16 : ℝ)) +
      cR * (jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) * N) ≤ q)
    (hinput : ∀ J : JetKernelTreeFiniteSpace p Q, J ∈ closedBall 0 R →
      ‖jetKernelIrrelevantInput p Q J + jetKernelLocalInput p Q l‖ ≤ N)
    (I J : JetKernelTreeFiniteSpace p Q) (hI : ‖I‖ ≤ R) (hJ : ‖J‖ ≤ R) :
    let F := fun K : JetKernelTreeFiniteSpace p Q =>
      jetKernelFixedCarry p Q hκ.le ζ hζ K +
        S.nonlinearMap Q hκ D k hd (1 / 96) ζ (by norm_num) hζ hreserve cR hcR.le htrim
          (jetKernelIrrelevantInput p Q K + jetKernelLocalInput p Q l)
    ‖F I - F J‖ ≤ q * ‖I - J‖ := by
  dsimp only
  let F := fun K : JetKernelTreeFiniteSpace p Q =>
    jetKernelFixedCarry p Q hκ.le ζ hζ K +
      S.nonlinearMap Q hκ D k hd (1 / 96) ζ (by norm_num) hζ hreserve cR hcR.le htrim
        (jetKernelIrrelevantInput p Q K + jetKernelLocalInput p Q l)
  have hlam : 0 ≤ c₁ / cΓ := (div_pos S.line_pos S.gram_pos).le
  have hderiv (K : JetKernelTreeFiniteSpace p Q) (hK : K ∈ closedBall 0 R) :
      HasFDerivAt F (fderiv ℂ F K) K ∧ ‖fderiv ℂ F K‖ ≤ q := by
    have hN := hinput K hK
    obtain ⟨L, hL, hb⟩ := S.fixedIrrelevantStep_hasFDerivAt Q hκ D k hd
      (1 / 96) ζ (by norm_num) hζ hreserve cR hcR.le htrim hcR K l
      ((mul_le_mul_of_nonneg_left hN hlam).trans hsmall)
    refine ⟨hL.differentiableAt.hasFDerivAt, ?_⟩
    rw [hL.fderiv]
    apply hb.trans
    apply le_trans _ hrate
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hN (by positivity))) hcR.le)
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun K hK => (hderiv K hK).1.hasFDerivWithinAt)
    (fun K hK => (hderiv K hK).2) (convex_closedBall (0 : JetKernelTreeFiniteSpace p Q) R)
    (by simpa using hJ) (by simpa using hI)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernelTreeShellControl.fixedIrrelevantStep_lipschitz_of_input_bound`

```lean
theorem JetKernelTreeShellControl.fixedIrrelevantStep_lipschitz_of_input_bound
 (l: JetFlowLocalVector) (R N q: ℝ)
 (hsmall: (c₁ / cΓ) * N ≤ 1)
 (hrate: (2 : ℝ) ^ (-(15 / 16 : ℝ)) +
 cR * (jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) * N) ≤ q)
 (hinput: ∀ J: JetKernelTreeFiniteSpace p Q, J ∈ closedBall 0 R →
 ‖jetKernelIrrelevantInput p Q J + jetKernelLocalInput p Q l‖ ≤ N)
 (I J: JetKernelTreeFiniteSpace p Q) (hI: ‖I‖ ≤ R) (hJ: ‖J‖ ≤ R):
 let F := fun K: JetKernelTreeFiniteSpace p Q =>
 jetKernelFixedCarry p Q hκ.le ζ hζ K +
 S.nonlinearMap Q hκ D k hd (1 / 96) ζ (by norm_num) hζ hreserve cR hcR.le htrim
 (jetKernelIrrelevantInput p Q K + jetKernelLocalInput p Q l)
 ‖F I - F J‖ ≤ q * ‖I - J‖
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
