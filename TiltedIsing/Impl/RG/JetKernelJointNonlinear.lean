-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelConcreteNonlinearIdentification
public import TiltedIsing.Impl.RG.JetKernelNormalizationTrim
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Tactic

/-! # Joint normalization dependence of the concrete nonlinear map

Theorem 5.17 [`thm:conditional-renormalized-trees`]. First normalize at a fixed reference
`a` with a strict degree reserve. The remaining factor is `(a / ζ)^(n/2)`.
It is represented by a normally convergent series of bounded degree
projections. Thus no unbounded normalization on a single chart is used.
The input and output charts of the actual nonlinear operation are at
scales `s` and `s/2`, respectively.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

variable {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
  (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
  (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
  (hκ : 0 < Q.κ) (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
  (ε : ℝ) (a : ℂ) (hε : ε ≤ 1 / 96) (ha : ‖a - 1‖ ≤ ε)
  (hreserve : (2 * ‖a‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
  (cR : ℝ) (hcR : 0 ≤ cR)
  (htrim : ∀ K : JetKernel p, (K.trim D k).normAt Q.κ Q.ρ (Q.s / 2) ≤
    ENNReal.ofReal cR * K.pretrimNorm Q.κ Q.ρ Q.s)

/-- Joint map in the complete input and output charts. -/
@[expose] noncomputable def JetKernelTreeShellControl.jointNonlinearMap
    (x : JetKernelFiniteInputSpace p Q × ℂ) :
    JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q) :=
  jetKernelDegreeOperator p (jetKernelHalfNormParameters Q) (a / x.2)
    (S.nonlinearMap Q hκ D k hd ε a hε ha hreserve cR hcR htrim x.1)

/-- The concrete joint map is analytic in both the input and normalization.
The strict reference reserve is an internal construction parameter. -/
theorem JetKernelTreeShellControl.jointNonlinearMap_analyticAt
    (V : JetKernelFiniteInputSpace p Q) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hratio : ‖a / ζ‖ < 1) (hV : ‖V‖ < (c₁ / cΓ)⁻¹) :
    AnalyticAt ℂ (S.jointNonlinearMap Q hκ D k hd ε a hε ha hreserve cR hcR htrim)
      (V, ζ) := by
  have hf := S.nonlinear_hasFPowerSeriesOnBall Q hκ D k hd ε a hε ha hreserve cR hcR htrim
  have hmem : V ∈ Metric.eball 0 (ENNReal.ofReal (c₁ / cΓ)⁻¹) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr
      (div_pos S.line_pos S.gram_pos))).mpr hV
  have hN := (hf.analyticAt_of_mem hmem).comp_of_eq
    ((ContinuousLinearMap.fst ℂ (JetKernelFiniteInputSpace p Q) ℂ).analyticAt (V, ζ)) rfl
  have hZ : AnalyticAt ℂ (fun x : JetKernelFiniteInputSpace p Q × ℂ => a / x.2) (V, ζ) := by
    exact analyticAt_const.mul
      (((ContinuousLinearMap.snd ℂ (JetKernelFiniteInputSpace p Q) ℂ).analyticAt (V, ζ)).inv hζ)
  exact (jetKernelDegreeScaling_analyticAt p (jetKernelHalfNormParameters Q)
    (a / ζ) hratio (S.nonlinearMap Q hκ D k hd ε a hε ha hreserve cR hcR htrim V)).comp_of_eq
      (hZ.prod hN) rfl

/-- Joint Fréchet derivative, including every normalization direction. -/
theorem JetKernelTreeShellControl.jointNonlinearMap_hasFDerivAt
    (V : JetKernelFiniteInputSpace p Q) (ζ : ℂ) (hζ : ζ ≠ 0)
    (hratio : ‖a / ζ‖ < 1) (hV : ‖V‖ < (c₁ / cΓ)⁻¹) :
    HasFDerivAt (S.jointNonlinearMap Q hκ D k hd ε a hε ha hreserve cR hcR htrim)
      (fderiv ℂ (S.jointNonlinearMap Q hκ D k hd ε a hε ha hreserve cR hcR htrim) (V, ζ))
      (V, ζ) :=
  (S.jointNonlinearMap_analyticAt Q hκ D k hd ε a hε ha hreserve cR hcR htrim
    V ζ hζ hratio hV).differentiableAt.hasFDerivAt

/-- Identification with the actual canonical contracted self and branching
parts at the variable normalization. -/
theorem JetKernelTreeShellControl.jointNonlinearMap_kernel
    (ha0 : a ≠ 0) (V : JetKernelFiniteInputSpace p Q) (ζ : ℂ)
    (hratio : ‖a / ζ‖ < 1) (hsmall : (c₁ / cΓ) * ‖V‖ ≤ 1) :
    (S.jointNonlinearMap Q hκ D k hd ε a hε ha hreserve cR hcR htrim (V, ζ)).val =
      ((((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ).trim D k).add
        ((((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V.val).normalize ζ).trim D k) := by
  unfold JetKernelTreeShellControl.jointNonlinearMap
  rw [jetKernelDegreeOperator_kernel p (jetKernelHalfNormParameters Q) (a / ζ) hratio,
    S.nonlinearMap_kernel Q hκ D k hd ε a hε ha hreserve cR hcR htrim V hsmall]
  have hadd (K L : JetKernel p) (b : ℕ → ℂ) :
      (K.add L).degreeMultiply b = (K.degreeMultiply b).add (L.degreeMultiply b) := by
    apply JetKernel.ext_value; funext n c x
    change _ * (_ + _) = _ * _ + _ * _
    ring
  rw [hadd, ← JetKernel.trim_degreeMultiply, ← JetKernel.trim_degreeMultiply,
    JetKernel.normalize_reference_degreeMultiply _ a ζ ha0,
    JetKernel.normalize_reference_degreeMultiply _ a ζ ha0]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `JetKernelTreeShellControl.jointNonlinearMap`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.jointNonlinearMap
 (x: JetKernelFiniteInputSpace p Q × ℂ):
 JetKernelTreeFiniteSpace p (jetKernelHalfNormParameters Q)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointNonlinearMap_analyticAt`

```lean
theorem JetKernelTreeShellControl.jointNonlinearMap_analyticAt
 (V: JetKernelFiniteInputSpace p Q) (ζ : ℂ) (hζ : ζ ≠ 0)
 (hratio: ‖a / ζ‖ < 1) (hV: ‖V‖ < (c₁ / cΓ)⁻¹):
 AnalyticAt ℂ (S.jointNonlinearMap Q hκ D k hd ε a hε ha hreserve cR hcR htrim)
 (V, ζ)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointNonlinearMap_hasFDerivAt`

```lean
theorem JetKernelTreeShellControl.jointNonlinearMap_hasFDerivAt
 (V: JetKernelFiniteInputSpace p Q) (ζ : ℂ) (hζ : ζ ≠ 0)
 (hratio: ‖a / ζ‖ < 1) (hV: ‖V‖ < (c₁ / cΓ)⁻¹):
 HasFDerivAt (S.jointNonlinearMap Q hκ D k hd ε a hε ha hreserve cR hcR htrim)
 (fderiv ℂ (S.jointNonlinearMap Q hκ D k hd ε a hε ha hreserve cR hcR htrim) (V, ζ))
 (V, ζ)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernelTreeShellControl.jointNonlinearMap_kernel`

```lean
theorem JetKernelTreeShellControl.jointNonlinearMap_kernel
 (ha0 : a ≠ 0) (V: JetKernelFiniteInputSpace p Q) (ζ : ℂ)
 (hratio: ‖a / ζ‖ < 1) (hsmall: (c₁ / cΓ) * ‖V‖ ≤ 1):
 (S.jointNonlinearMap Q hκ D k hd ε a hε ha hreserve cR hcR htrim (V, ζ)).val =
 ((((jetKernelCanonicalIntegration (fun _ => g)).selfPart 0 V.val).normalize ζ).trim D k).add
 ((((jetKernelCanonicalIntegration (fun _ => g)).branchingPart 0 V.val).normalize ζ).trim D k)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
