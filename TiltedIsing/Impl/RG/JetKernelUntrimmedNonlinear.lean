-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelUntrimmedSeries
public import TiltedIsing.Impl.RG.JetKernelScaledAnalytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! # Analytic realization before local readout
 The output retains all finite-norm degrees,
including the local quadratic and quartic coefficients. This makes
the readout available as a continuous linear map after the normal sum.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 ≤ Q.κ) (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
  (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)

/-- Complete raw branching coefficient of arity n+2. -/
@[expose] noncomputable def JetKernelTreeShellControl.branchingUntrimmedCoefficients (n : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin (n + 2) => JetKernelFiniteInputSpace p Q)
      (JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q)) :=
  S.homogeneousUntrimmedContinuous Q hκ ε ζ hε hζ hreserve (r := n + 1) (by omega)

/-- The same homogeneous coefficient bound holds before trimming. -/
theorem JetKernelTreeShellControl.branchingUntrimmedCoefficients_norm_le (n : ℕ) :
    ‖S.branchingUntrimmedCoefficients Q hκ ε ζ hε hζ hreserve n‖ ≤
      jetKernelOneStepMajorant n (c₁ / cΓ) 1 := by
  have hb := S.homogeneousUntrimmedContinuous_norm_le Q hκ ε ζ hε hζ hreserve
    (r := n + 1) (by omega)
  have he : jetKernelDatumConstant (n + 1) c₁ cΓ = jetKernelOneStepMajorant n (c₁ / cΓ) 1 := by
    rw [jetKernelOneStepMajorant_eq]
    simp only [jetKernelDatumConstant, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      one_pow, mul_one, inv_pow, one_div]
    ring
  exact hb.trans_eq he

/-- The actual untrimmed contracted nonlinear map. -/
@[expose] noncomputable def JetKernelTreeShellControl.untrimmedNonlinearMap
    (V : JetKernelFiniteInputSpace p Q) :
    JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q) :=
  S.selfUntrimmedLinear Q hκ ε ζ hε hζ hreserve V +
    ∑' n, S.branchingUntrimmedCoefficients Q hκ ε ζ hε hζ hreserve n (fun _ => V)

/-- Banach-valued power-series realization of the raw contracted map. -/
theorem JetKernelTreeShellControl.untrimmedNonlinear_hasFPowerSeriesOnBall :
    let L := S.selfUntrimmedLinear Q hκ ε ζ hε hζ hreserve
    let B := S.branchingUntrimmedCoefficients Q hκ ε ζ hε hζ hreserve
    HasFPowerSeriesOnBall (S.untrimmedNonlinearMap Q hκ ε ζ hε hζ hreserve)
      (L.fpowerSeries 0 + jetKernelBranchingFormalSeries B) 0 (ENNReal.ofReal (c₁ / cΓ)⁻¹) := by
  dsimp only
  have hr : 0 < ENNReal.ofReal (c₁ / cΓ)⁻¹ :=
    ENNReal.ofReal_pos.mpr (inv_pos.mpr (div_pos S.line_pos S.gram_pos))
  have hf := jetKernelNonlinear_hasFPowerSeriesOnBall_of_scaled_operatorBounds
    (jetKernelBranchingFormalSeries (S.branchingUntrimmedCoefficients Q hκ ε ζ hε hζ hreserve))
    (c₁ / cΓ) 1 (div_pos S.line_pos S.gram_pos) (by norm_num) rfl rfl
    (by
      intro n
      change ‖S.branchingUntrimmedCoefficients Q hκ ε ζ hε hζ hreserve n‖ ≤
        1 * jetKernelOneStepMajorant n (c₁ / cΓ) 1
      simpa only [one_mul] using
        S.branchingUntrimmedCoefficients_norm_le Q hκ ε ζ hε hζ hreserve n)
  have hb := hf.congr (fun x _ => jetKernelBranchingFormalSeries_sum
    (S.branchingUntrimmedCoefficients Q hκ ε ζ hε hζ hreserve) x)
  exact (((S.selfUntrimmedLinear Q hκ ε ζ hε hζ hreserve).hasFPowerSeriesOnBall 0).mono
    hr le_top).add hb

/-- Fréchet derivative bound before the readout is applied. -/
theorem JetKernelTreeShellControl.untrimmedNonlinear_hasFDerivAt
    (V : JetKernelFiniteInputSpace p Q) (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    ∃ L : JetKernelFiniteInputSpace p Q →L[ℂ]
      JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q),
      HasFDerivAt (S.untrimmedNonlinearMap Q hκ ε ζ hε hζ hreserve) L V ∧
      ‖L‖ ≤ jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) * ‖V‖ := by
  obtain ⟨hL, hb⟩ := jetKernelOneStep_hasFDerivAt_series_of_operatorBounds
    (S.branchingUntrimmedCoefficients Q hκ ε ζ hε hζ hreserve)
    (c₁ / cΓ) (div_pos S.line_pos S.gram_pos)
    (S.branchingUntrimmedCoefficients_norm_le Q hκ ε ζ hε hζ hreserve) V hsmall
  let L := S.selfUntrimmedLinear Q hκ ε ζ hε hζ hreserve
  refine ⟨L + _, L.hasFDerivAt.add hL, ?_⟩
  exact (norm_add_le _ _).trans (add_le_add
    (S.selfUntrimmedLinear_norm_le Q hκ ε ζ hε hζ hreserve) hb)

/-- Normal convergence of the raw branching diagonal on the ball. -/
theorem JetKernelTreeShellControl.branchingUntrimmed_norm_summable
    (V : JetKernelFiniteInputSpace p Q) (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    Summable (fun n =>
      ‖S.branchingUntrimmedCoefficients Q hκ ε ζ hε hζ hreserve n (fun _ => V)‖) := by
  let B := S.branchingUntrimmedCoefficients Q hκ ε ζ hε hζ hreserve
  have hlam : 0 ≤ c₁ / cΓ := (div_pos S.line_pos S.gram_pos).le
  have hb (n : ℕ) : ‖B n (fun _ => V)‖ ≤ jetKernelOneStepMajorant n (c₁ / cΓ) ‖V‖ := by
    calc
      _ ≤ ‖B n‖ * ∏ _ : Fin (n + 2), ‖V‖ := (B n).le_opNorm _
      _ ≤ jetKernelOneStepMajorant n (c₁ / cΓ) 1 * ∏ _ : Fin (n + 2), ‖V‖ :=
        mul_le_mul_of_nonneg_right
          (S.branchingUntrimmedCoefficients_norm_le Q hκ ε ζ hε hζ hreserve n)
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      _ = _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          jetKernelOneStepMajorant, one_pow, mul_one, mul_pow, pow_add]
        ring
  apply ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left ((c₁ / cΓ) * ‖V‖ ^ 2)).of_nonneg_of_le
      (fun _ => norm_nonneg _)
  intro n
  exact (hb n).trans (jetKernelOneStepMajorant_le n (c₁ / cΓ) ‖V‖ hlam (norm_nonneg _) hsmall).2

/-- The raw nonlinear Banach map is the actual normalized contracted kernel. -/
theorem JetKernelTreeShellControl.untrimmedNonlinearMap_kernel
    (V : JetKernelFiniteInputSpace p Q) (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    (S.untrimmedNonlinearMap Q hκ ε ζ hε hζ hreserve V).val =
      (((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ).add
        (((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V.val).normalize ζ) := by
  change _ + _ = _
  rw [S.selfUntrimmedLinear_kernel Q hκ ε ζ hε hζ hreserve V,
    jetKernelInputChart_tsum_kernel (jetKernelHalfNormParameters Q) _
      (S.branchingUntrimmed_norm_summable Q hκ ε ζ hε hζ hreserve V hsmall)]
  congr 1
  have he (n : ℕ) :
      (S.branchingUntrimmedCoefficients Q hκ ε ζ hε hζ hreserve n (fun _ => V)).val =
        JetKernel.tsum (fun d : JetKernelOneStepColorDatum (n + 2) =>
          ((JetKernel.oneStepColorContraction g (n + 2) d (fun _ => V.val)).smul
            ((Nat.factorial (n + 2) : ℂ)⁻¹)).normalize ζ) :=
    S.homogeneousUntrimmedContinuous_kernel Q hκ ε ζ hε hζ hreserve (r := n + 1) (by omega) _
  simp_rw [he]
  rw [JetKernelIntegration.branchingPart, JetKernel.normalize_tsum]
  apply congrArg JetKernel.tsum
  funext n
  exact (JetKernel.normalize_tsum _ ζ).symm

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `JetKernelTreeShellControl.branchingUntrimmedCoefficients`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.branchingUntrimmedCoefficients (n: ℕ):
 ContinuousMultilinearMap ℂ (fun _ : Fin (n + 2) => JetKernelFiniteInputSpace p Q)
 (JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q))
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.branchingUntrimmedCoefficients_norm_le`

```lean
theorem JetKernelTreeShellControl.branchingUntrimmedCoefficients_norm_le (n: ℕ):
 ‖S.branchingUntrimmedCoefficients Q hκ ε ζ hε hζ hreserve n‖ ≤
 jetKernelOneStepMajorant n (c₁ / cΓ) 1
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.untrimmedNonlinearMap`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.untrimmedNonlinearMap
 (V: JetKernelFiniteInputSpace p Q):
 JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.untrimmedNonlinear_hasFPowerSeriesOnBall`

```lean
theorem JetKernelTreeShellControl.untrimmedNonlinear_hasFPowerSeriesOnBall:
 let L
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.untrimmedNonlinear_hasFDerivAt`

```lean
theorem JetKernelTreeShellControl.untrimmedNonlinear_hasFDerivAt
 (V: JetKernelFiniteInputSpace p Q) (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 ∃ L: JetKernelFiniteInputSpace p Q →L[ℂ]
 JetKernelFiniteInputSpace p (jetKernelHalfNormParameters Q),
 HasFDerivAt (S.untrimmedNonlinearMap Q hκ ε ζ hε hζ hreserve) L V ∧
 ‖L‖ ≤ jetKernelSelfConstant cΓ Q.ρ + 4 * (c₁ / cΓ) * ‖V‖
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.branchingUntrimmed_norm_summable`

```lean
theorem JetKernelTreeShellControl.branchingUntrimmed_norm_summable
 (V: JetKernelFiniteInputSpace p Q) (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 Summable (fun n =>
 ‖S.branchingUntrimmedCoefficients Q hκ ε ζ hε hζ hreserve n (fun _ => V)‖)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.untrimmedNonlinearMap_kernel`

```lean
theorem JetKernelTreeShellControl.untrimmedNonlinearMap_kernel
 (V: JetKernelFiniteInputSpace p Q) (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 (S.untrimmedNonlinearMap Q hκ ε ζ hε hζ hreserve V).val =
 (((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ).add
 (((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V.val).normalize ζ)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
