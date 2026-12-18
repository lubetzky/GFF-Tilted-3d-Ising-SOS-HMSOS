-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLocalInputChart
public import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
public import TiltedIsing.Impl.RG.JetKernelReadoutBound
import Mathlib.Tactic

/-! # Continuous readout of the full finite kernel chart

§5.4.1 [`sec:infrared-scales`]. The readout
must be applied before trimming: the irrelevant output chart alone
does not retain the beta function. This module uses the source symbol
jets and the existing seven-coordinate norm.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The seven-coordinate norm is bounded by the source magnitude. -/
theorem jetFlowLocalEncode_norm_le_magnitude (l : JetLocalCoefficients) :
    ‖jetFlowLocalEncode l‖ ≤ (l.magnitude : ℝ) := by
  have hν (w : Fin 2) : ‖l.nu w‖ ≤ (l.magnitude : ℝ) := by
    exact_mod_cast (Finset.le_sup (s := Finset.univ) (f := fun w : Fin 2 => ‖l.nu w‖₊)
      (Finset.mem_univ w)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hv (w a : Fin 2) : ‖l.slope w a‖ ≤ (l.magnitude : ℝ) := by
    exact_mod_cast (Finset.le_sup (s := Finset.univ)
      (f := fun wa : Fin 2 × Fin 2 => ‖l.slope wa.1 wa.2‖₊)
      (Finset.mem_univ (w, a))).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hq : ‖l.quartic‖ ≤ (l.magnitude : ℝ) := by
    exact_mod_cast (le_max_right
      (max (Finset.univ.sup (fun w : Fin 2 => ‖l.nu w‖₊))
        (Finset.univ.sup (fun wa : Fin 2 × Fin 2 => ‖l.slope wa.1 wa.2‖₊))) ‖l.quartic‖₊)
  change max ‖l.nu‖ (max ‖l.slope‖ ‖l.quartic‖) ≤ _
  exact max_le ((pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).mpr hν)
    (max_le ((pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).mpr fun w =>
      (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).mpr (hv w)) hq)

/-- Readout homogeneity holds for the actual Fourier derivative, including
the white-leg sign convention. -/
theorem JetKernel.localReadout_smul {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (c : ℂ) (s : ℝ) :
    jetFlowLocalEncode ((K.smul c).localReadout s) = c • jetFlowLocalEncode (K.localReadout s) := by
  apply Prod.ext
  · funext w
    change (K.smul c).symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ) = _
    rw [K.symbol_smul]
    change c * _ / (s : ℂ) = c * (_ / (s : ℂ))
    ring
  · apply Prod.ext
    · funext w a
      change deriv (fun t : ℝ => (K.smul c).symbol 1 (jetQuadraticLabels w)
        (fun _ => t • jetMomentumBasis a)) 0 = _
      simp_rw [K.symbol_smul]
      exact deriv_const_mul_field c
    · exact K.symbol_smul c 3 id 0

/-- The source readout is a linear map on every full finite chart. -/
@[expose] noncomputable def jetKernelReadoutLinear
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ) :
    JetKernelFiniteInputSpace p Q →ₗ[ℂ] JetFlowLocalVector where
  toFun K := jetFlowLocalEncode (K.val.localReadout Q.s)
  map_add' K L := by
    change jetFlowLocalEncode ((K.val.add L.val).localReadout Q.s) = _
    rw [K.property.localReadout_add L.property hκ Q.rho_pos Q.scale_pos]
    rfl
  map_smul' c K := K.val.localReadout_smul c Q.s

/-- The actual readout operator bound, before trimming. -/
theorem jetKernelReadoutLinear_bound
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    (CL : ℝ) (hbound : ∀ K : JetKernel p, K.FiniteAt Q.κ Q.ρ Q.s →
      ENNReal.ofReal ((K.localReadout Q.s).magnitude : ℝ) ≤
        ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.normAt Q.κ Q.ρ Q.s)
    (hCL : 0 ≤ CL) (K : JetKernelFiniteInputSpace p Q) :
    ‖jetKernelReadoutLinear p Q hκ K‖ ≤ CL * Q.ρ⁻¹ ^ 2 * ‖K‖ := by
  have hb := hbound K.val K.property
  rw [jetKernelFiniteInputSpace_norm_eq,
    ← ENNReal.ofReal_mul (by positivity)] at hb
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (NNReal.coe_nonneg _), ENNReal.toReal_ofReal (by positivity)] at hh
  exact (jetFlowLocalEncode_norm_le_magnitude _).trans hh

/-- A continuous readout into the genuine seven-dimensional local space. -/
@[expose] noncomputable def jetKernelReadoutContinuous
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
    (CL : ℝ) (hCL : 0 ≤ CL)
    (hbound : ∀ K : JetKernel p, K.FiniteAt Q.κ Q.ρ Q.s →
      ENNReal.ofReal ((K.localReadout Q.s).magnitude : ℝ) ≤
        ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.normAt Q.κ Q.ρ Q.s) :
    JetKernelFiniteInputSpace p Q →L[ℂ] JetFlowLocalVector :=
  (jetKernelReadoutLinear p Q hκ).mkContinuous (CL * Q.ρ⁻¹ ^ 2)
    (jetKernelReadoutLinear_bound p Q hκ CL hbound hCL)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `jetFlowLocalEncode_norm_le_magnitude`

```lean
theorem jetFlowLocalEncode_norm_le_magnitude (l: JetLocalCoefficients):
 ‖jetFlowLocalEncode l‖ ≤ (l.magnitude: ℝ)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `JetKernel.localReadout_smul`

```lean
theorem JetKernel.localReadout_smul {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (c: ℂ) (s: ℝ):
 jetFlowLocalEncode ((K.smul c).localReadout s) = c • jetFlowLocalEncode (K.localReadout s)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelReadoutLinear`

```lean
@[expose] noncomputable def jetKernelReadoutLinear
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (hκ : 0 < Q.κ):
 JetKernelFiniteInputSpace p Q →ₗ[ℂ] JetFlowLocalVector
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelReadoutLinear_bound`

```lean
theorem jetKernelReadoutLinear_bound
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
 (CL: ℝ) (hbound: ∀ K: JetKernel p, K.FiniteAt Q.κ Q.ρ Q.s →
 ENNReal.ofReal ((K.localReadout Q.s).magnitude: ℝ) ≤
 ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.normAt Q.κ Q.ρ Q.s)
 (hCL: 0 ≤ CL) (K: JetKernelFiniteInputSpace p Q):
 ‖jetKernelReadoutLinear p Q hκ K‖ ≤ CL * Q.ρ⁻¹ ^ 2 * ‖K‖
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelReadoutContinuous`

```lean
@[expose] noncomputable def jetKernelReadoutContinuous
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (hκ : 0 < Q.κ)
 (CL: ℝ) (hCL: 0 ≤ CL)
 (hbound: ∀ K: JetKernel p, K.FiniteAt Q.κ Q.ρ Q.s →
 ENNReal.ofReal ((K.localReadout Q.s).magnitude: ℝ) ≤
 ENNReal.ofReal (CL * Q.ρ⁻¹ ^ 2) * K.normAt Q.κ Q.ρ Q.s):
 JetKernelFiniteInputSpace p Q →L[ℂ] JetFlowLocalVector
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
