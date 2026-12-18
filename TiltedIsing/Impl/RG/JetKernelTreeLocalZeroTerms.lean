-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimLocalCongruence
public import TiltedIsing.Impl.RG.JetKernelOneStepZeroInput
import Mathlib.Tactic

/-!
# Exact zero local one-child terms
 The local
one-child terms are deleted only after proving that their trimmed
signed kernels vanish. No estimate or infinite datum-sum cancellation
is used to delete an individual contracted datum.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Every actual canonical contracted one-child map annihilates a zero
input coefficientwise, independently of any convergence estimate. -/
theorem jetKernelTreeCanonicalSelf_zero {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (z : JetKernelOneStepCanonicalSelfIndex) :
    JetKernel.oneStepCanonicalSelf g z (JetKernel.zero p) = JetKernel.zero p := by
  apply JetKernel.ext_value
  funext n a x
  exact JetKernel.oneStepColorContraction_value_zero_of_input_zero g z.datum
    (fun _ => JetKernel.zero p) 0 (fun _ _ _ => rfl) n a x

/-- A single local endpoint, at one fixed contracted datum, has zero
trimmed kernel. The statement applies before summing the self data. -/
theorem jetKernelTreeCanonicalSelf_localize_trim_zero {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (z : JetKernelOneStepCanonicalSelfIndex)
    (s : ℝ) (l : JetLocalCoefficients) (ζ : ℂ) (D : InfraredShellData) (k : ℕ) :
    ((JetKernel.oneStepCanonicalSelf g z (JetKernel.localize p s l)).normalize ζ).trim D k =
      JetKernel.zero p := by
  have hz : (JetKernel.zero p).IsIrrelevant :=
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hadd : (JetKernel.localize p s l).add (JetKernel.zero p) =
      JetKernel.localize p s l := by
    apply JetKernel.ext_value
    funext n a x
    exact add_zero _
  have he := JetKernel.trim_eq_of_eq_off_selfLocal
    ((JetKernel.oneStepCanonicalSelf g z (JetKernel.localize p s l)).normalize ζ)
    (JetKernel.zero p) (fun n a x hx => by
      have hc := jetCanonicalSelf_add_local_value g z s l (JetKernel.zero p) n a x hx
      rw [hadd, jetKernelTreeCanonicalSelf_zero] at hc
      change ζ⁻¹ ^ (n / 2) * _ = 0
      rw [hc]
      exact mul_zero _) D k
  exact he.trans (hz.trim_eq D k)

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreeCanonicalSelf_zero`

```lean
theorem jetKernelTreeCanonicalSelf_zero {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (z : JetKernelOneStepCanonicalSelfIndex) :
    JetKernel.oneStepCanonicalSelf g z (JetKernel.zero p) = JetKernel.zero p
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeCanonicalSelf_localize_trim_zero`

```lean
theorem jetKernelTreeCanonicalSelf_localize_trim_zero {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (z : JetKernelOneStepCanonicalSelfIndex)
    (s : ℝ) (l : JetLocalCoefficients) (ζ : ℂ) (D : InfraredShellData) (k : ℕ) :
    ((JetKernel.oneStepCanonicalSelf g z (JetKernel.localize p s l)).normalize ζ).trim D k =
      JetKernel.zero p
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
