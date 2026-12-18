-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksSuffix
public import TiltedIsing.Impl.RG.InfraredCovariance
import Mathlib.Tactic

/-!
# Exact scale shifts for propagator-mark suffixes
 A restart uses a smaller chart radius,
the original cutoff profile and the same absolute scale at every
Taylor coefficient. No resampling or extra trimming is inserted.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The same shell construction, with its initial dyadic scale at k. -/
@[expose] noncomputable def jetPropagatorMarkShiftShell (D : InfraredShellData) (k : ℕ) :
    InfraredShellData :=
  { D with
    dStar := ⟨infraredScale D k, div_pos D.dStar.property (by positivity)⟩
    chart_radius := (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D k)
      (by norm_num : (0 : ℝ) ≤ 4)).trans_lt D.chart_radius
    dStar_small := fun w => (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D k)
      (by norm_num : (0 : ℝ) ≤ 4)).trans_lt (D.dStar_small w)
    zero_separation := (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D k)
      (by norm_num : (0 : ℝ) ≤ 8)).trans_lt D.zero_separation }

/-- The shifted shell scale is exactly the original absolute scale. -/
theorem jetPropagatorMarkShiftShell_scale (D : InfraredShellData) (k n : ℕ) :
    infraredScale (jetPropagatorMarkShiftShell D k) n = infraredScale D (k + n) := by
  change (D.dStar.val / (2 : ℝ) ^ k) / (2 : ℝ) ^ n =
    D.dStar.val / (2 : ℝ) ^ (k + n)
  rw [pow_add, div_div]

/-- The external sampling cutoff is unchanged at the absolute scale. -/
theorem jetPropagatorMarkShiftShell_cutoff (D : InfraredShellData) (k n : ℕ) :
    renormalizedExternalCutoff (jetPropagatorMarkShiftShell D k) n =
      renormalizedExternalCutoff D (k + n) := by
  funext q
  simp only [renormalizedExternalCutoff, jetPropagatorMarkShiftShell_scale]

/-- Any sampler whose kernel agrees at the two indices gives the same
integral Taylor coefficient. -/
theorem jetPropagatorMarkShiftShell_taylor_of_kernel [JetSamplingKernel]
    (D : InfraredShellData) (k n r : ℕ)
    (h : JetSamplingKernel.kernel (jetPropagatorMarkShiftShell D k) n =
      JetSamplingKernel.kernel D (k + n))
    (z y : ℤ × ℤ) :
    jetTaylorSampling (jetPropagatorMarkShiftShell D k) n r z y =
      jetTaylorSampling D (k + n) r z y := by
  simp only [jetTaylorSampling, h]

/-- Trimming at a shifted index agrees once the sampling kernels at
the two indices agree. -/
theorem jetPropagatorMarkShiftShell_trim_of_kernel [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (D : InfraredShellData) (k n : ℕ)
    (h : JetSamplingKernel.kernel (jetPropagatorMarkShiftShell D k) n =
      JetSamplingKernel.kernel D (k + n)) :
    K.trim (jetPropagatorMarkShiftShell D k) n = K.trim D (k + n) := by
  have hq (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
      K.quadraticTrimCoefficient (jetPropagatorMarkShiftShell D k) n a y =
        K.quadraticTrimCoefficient D (k + n) a y := by
    simp only [JetKernel.quadraticTrimCoefficient,
      jetPropagatorMarkShiftShell_taylor_of_kernel D k n _ h]
  have hf (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
      K.quarticTrimCoefficient (jetPropagatorMarkShiftShell D k) n a x =
        K.quarticTrimCoefficient D (k + n) a x := by
    simp only [JetKernel.quarticTrimCoefficient,
      jetPropagatorMarkShiftShell_taylor_of_kernel D k n _ h]
  have hc : K.trimRelativeCoefficients (jetPropagatorMarkShiftShell D k) n =
      K.trimRelativeCoefficients D (k + n) := by
    funext m a x
    rcases m with _ | _ | _ | _ | m <;>
      simp only [JetKernel.trimRelativeCoefficients, hq, hf]
  unfold JetKernel.trim
  rw [hc]

private theorem circular_kernel_shift (D : InfraredShellData) (k n : ℕ) :
    @JetSamplingKernel.kernel jetCircularSamplingKernel (jetPropagatorMarkShiftShell D k) n =
      @JetSamplingKernel.kernel jetCircularSamplingKernel D (k + n) := by
  change shellInverseFourierInterpolation (renormalizedExternalCutoff (jetPropagatorMarkShiftShell D k) n) =
    shellInverseFourierInterpolation (renormalizedExternalCutoff D (k + n))
  rw [jetPropagatorMarkShiftShell_cutoff]

/-- Both Taylor orders use exactly the original circular sampling coefficient. -/
theorem jetPropagatorMarkShiftShell_taylor (D : InfraredShellData) (k n r : ℕ)
    (z y : ℤ × ℤ) :
    jetTaylorSampling (jetPropagatorMarkShiftShell D k) n r z y =
      jetTaylorSampling D (k + n) r z y :=
  jetPropagatorMarkShiftShell_taylor_of_kernel D k n r (circular_kernel_shift D k n) z y

/-- Trimming at a shifted index with the original circular sampler. -/
theorem jetPropagatorMarkShiftShell_trim {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (D : InfraredShellData) (k n : ℕ) :
    K.trim (jetPropagatorMarkShiftShell D k) n = K.trim D (k + n) :=
  jetPropagatorMarkShiftShell_trim_of_kernel K D k n (circular_kernel_shift D k n)

/-- Restrict the prescribed history to the suffix starting at k. -/
@[expose] def jetPropagatorMarkShiftHistory (H : JetKernelPrescribedHistory) (k : ℕ) :
    JetKernelPrescribedHistory where
  localCoefficients n := H.localCoefficients (k + n)
  normalization n := H.normalization (k + n)

set_option backward.isDefEq.respectTransparency false in
/-- The self part at a shifted index uses the original pairing. -/
theorem jetPropagatorMarkShift_selfPart {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (k n : ℕ) (V : JetKernel p) :
    (jetKernelCanonicalIntegration (fun i => g (k + i))).selfPart n V =
      (jetKernelCanonicalIntegration g).selfPart (k + n) V := by
  unfold JetKernelIntegration.selfPart
  apply congrArg JetKernel.tsum
  funext z
  change JetKernel.oneStepCanonicalSelf (g (k + n)) z V =
    JetKernel.oneStepCanonicalSelf (g (k + n)) z V
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The branching part at a shifted index uses the original pairing. -/
theorem jetPropagatorMarkShift_branchingPart {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (k n : ℕ) (V : JetKernel p) :
    (jetKernelCanonicalIntegration (fun i => g (k + i))).branchingPart n V =
      (jetKernelCanonicalIntegration g).branchingPart (k + n) V := by
  unfold JetKernelIntegration.branchingPart
  apply congrArg JetKernel.tsum
  funext r
  apply congrArg JetKernel.tsum
  funext d
  change (JetKernel.oneStepColorContraction (g (k + n)) (r + 2) d (fun _ => V)).smul _ =
    (JetKernel.oneStepColorContraction (g (k + n)) (r + 2) d (fun _ => V)).smul _
  rfl

/-- The canonical integration at a shifted index is the original one. -/
theorem jetPropagatorMarkShift_integration {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (k n : ℕ) (V : JetKernel p) :
    (jetKernelCanonicalIntegration (fun i => g (k + i))).integration n V =
      (jetKernelCanonicalIntegration g).integration (k + n) V := by
  unfold JetKernelIntegration.integration
  rw [jetPropagatorMarkShift_selfPart, jetPropagatorMarkShift_branchingPart]

set_option backward.isDefEq.respectTransparency false in
/-- The zero-based recursion is exactly
the original absolute-scale suffix. Its initial kernel is not retrimmed. -/
theorem jetPropagatorMarkShift_flowFrom {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (k : ℕ) (I : JetKernel p) (n : ℕ) :
    jetFlowFrom (jetKernelCanonicalIntegration (fun i => g (k + i)))
      (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k) I n =
        jetFlowSuffix (jetKernelCanonicalIntegration g) D H k I n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [jetFlowFrom, jetFlowSuffix]
    rw [ih]
    simp only [jetPropagatorMarkShiftHistory,
      jetPropagatorMarkShiftShell_scale, jetPropagatorMarkShift_integration,
      jetPropagatorMarkShiftShell_trim, Nat.add_succ, Nat.add_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The shifted beta readout is the original absolute-scale suffix
readout, with the same propagated input subtraction. -/
theorem jetPropagatorMarkShift_betaFrom {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (k : ℕ) (I : JetKernel p) (n : ℕ) :
    jetFlowBetaFrom (jetKernelCanonicalIntegration (fun i => g (k + i)))
      (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k) I n =
        jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k I n := by
  simp only [jetFlowBetaFrom, jetFlowBetaSuffix]
  rw [jetPropagatorMarkShift_flowFrom]
  simp only [jetPropagatorMarkShiftHistory, jetPropagatorMarkShiftShell_scale,
    jetPropagatorMarkShift_integration, Nat.add_succ]

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetPropagatorMarkShiftShell_scale`

```lean
theorem jetPropagatorMarkShiftShell_scale (D : InfraredShellData) (k n : ℕ) :
    infraredScale (jetPropagatorMarkShiftShell D k) n = infraredScale D (k + n)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetPropagatorMarkShiftShell_cutoff`

```lean
theorem jetPropagatorMarkShiftShell_cutoff (D : InfraredShellData) (k n : ℕ) :
    renormalizedExternalCutoff (jetPropagatorMarkShiftShell D k) n =
      renormalizedExternalCutoff D (k + n)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetPropagatorMarkShiftShell_taylor`

```lean
theorem jetPropagatorMarkShiftShell_taylor (D : InfraredShellData) (k n r : ℕ)
    (z y : ℤ × ℤ) :
    jetTaylorSampling (jetPropagatorMarkShiftShell D k) n r z y =
      jetTaylorSampling D (k + n) r z y
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetPropagatorMarkShiftShell_trim`

```lean
theorem jetPropagatorMarkShiftShell_trim {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (D : InfraredShellData) (k n : ℕ) :
    K.trim (jetPropagatorMarkShiftShell D k) n = K.trim D (k + n)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetPropagatorMarkShift_selfPart`

```lean
theorem jetPropagatorMarkShift_selfPart {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (k n : ℕ) (V : JetKernel p) :
    (jetKernelCanonicalIntegration (fun i => g (k + i))).selfPart n V =
      (jetKernelCanonicalIntegration g).selfPart (k + n) V
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetPropagatorMarkShift_branchingPart`

```lean
theorem jetPropagatorMarkShift_branchingPart {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (k n : ℕ) (V : JetKernel p) :
    (jetKernelCanonicalIntegration (fun i => g (k + i))).branchingPart n V =
      (jetKernelCanonicalIntegration g).branchingPart (k + n) V
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetPropagatorMarkShift_integration`

```lean
theorem jetPropagatorMarkShift_integration {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (k n : ℕ) (V : JetKernel p) :
    (jetKernelCanonicalIntegration (fun i => g (k + i))).integration n V =
      (jetKernelCanonicalIntegration g).integration (k + n) V
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetPropagatorMarkShift_flowFrom`

```lean
theorem jetPropagatorMarkShift_flowFrom {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (k : ℕ) (I : JetKernel p) (n : ℕ) :
    jetFlowFrom (jetKernelCanonicalIntegration (fun i => g (k + i)))
      (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k) I n =
        jetFlowSuffix (jetKernelCanonicalIntegration g) D H k I n
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetPropagatorMarkShift_betaFrom`

```lean
theorem jetPropagatorMarkShift_betaFrom {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (k : ℕ) (I : JetKernel p) (n : ℕ) :
    jetFlowBetaFrom (jetKernelCanonicalIntegration (fun i => g (k + i)))
      (jetPropagatorMarkShiftShell D k) (jetPropagatorMarkShiftHistory H k) I n =
        jetFlowBetaSuffix (jetKernelCanonicalIntegration g) D H k I n
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
