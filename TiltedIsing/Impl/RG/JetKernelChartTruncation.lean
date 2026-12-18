-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelChartCompleteness
public import TiltedIsing.Impl.RG.JetKernelTruncation
import Mathlib.Tactic

/-!
# Degree and range truncation in the Banach kernel charts

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The actual coefficient
truncation is a continuous linear contraction on the full finite
irrelevant space, and converges to each input in its genuine Banach
norm. This does not assume or assert a Lipschitz estimate for the
nonlinear flow, nor uniform convergence on a whole infinite-dimensional
norm ball.
-/

public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG

/-- Joint degree and range truncation costs exactly one in the norm. -/
theorem JetKernel.truncate_normAt_le {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (N : ℕ) (κ ρ s : ℝ) :
    (K.truncate N).normAt κ ρ s ≤ K.normAt κ ρ s := by
  rw [(K.truncate N).normAt_eq_coefficientMass, K.normAt_eq_coefficientMass]
  apply ENNReal.tsum_le_tsum
  intro j
  simp only [JetKernel.coefficientNormMass, JetKernel.truncate]
  split_ifs <;> simp

/-- The source degree/range cutoffs preserve irrelevant support exactly. -/
theorem JetKernel.IsIrrelevant.truncate {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} (hK : K.IsIrrelevant) (N : ℕ) :
    (K.truncate N).IsIrrelevant := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha x
    simp only [JetKernel.truncate, hK.1 a ha x, ite_self]
  · intro a ha x
    simp only [JetKernel.truncate, hK.2.1 a ha x, ite_self]
  · intro a ha x
    simp only [JetKernel.truncate, hK.2.2 a ha x, ite_self]

/-- The actual joint cutoff as a linear map on the complete carrier. -/
@[expose] noncomputable def jetKernelChartTruncateLinear
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (N : ℕ) :
    JetKernelTreeFiniteSpace p Q →ₗ[ℂ] JetKernelTreeFiniteSpace p Q where
  toFun K := ⟨K.val.truncate N, K.property.1.truncate N,
    (K.val.truncate_normAt_le N Q.κ Q.ρ Q.s).trans_lt K.property.2⟩
  map_add' K L := by
    apply Subtype.ext
    apply JetKernel.ext_value
    funext n a x
    change (if n ≤ N ∧ (jetPositionDiameter x : ℝ) ≤ N then _ + _ else 0) =
      (if n ≤ N ∧ (jetPositionDiameter x : ℝ) ≤ N then _ else 0) +
      (if n ≤ N ∧ (jetPositionDiameter x : ℝ) ≤ N then _ else 0)
    split_ifs <;> simp
  map_smul' c K := by
    apply Subtype.ext
    apply JetKernel.ext_value
    funext n a x
    change (if n ≤ N ∧ (jetPositionDiameter x : ℝ) ≤ N then c * _ else 0) =
      c * (if n ≤ N ∧ (jetPositionDiameter x : ℝ) ≤ N then _ else 0)
    split_ifs <;> simp

/-- The exact cutoff is a norm contraction. -/
theorem jetKernelChartTruncateLinear_bound
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (N : ℕ)
    (K : JetKernelTreeFiniteSpace p Q) :
    ‖jetKernelChartTruncateLinear p Q N K‖ ≤ ‖K‖ :=
  ENNReal.toReal_mono K.property.2.ne (K.val.truncate_normAt_le N Q.κ Q.ρ Q.s)

/-- The coefficient cutoff as a continuous linear contraction. -/
@[expose] noncomputable def jetKernelChartTruncate
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (N : ℕ) :
    JetKernelTreeFiniteSpace p Q →L[ℂ] JetKernelTreeFiniteSpace p Q :=
  (jetKernelChartTruncateLinear p Q N).mkContinuous 1 (by
    intro K
    simpa only [one_mul] using jetKernelChartTruncateLinear_bound p Q N K)

/-- The Banach norm of the approximation error is exactly the extended
norm of the actual discarded coefficient family. -/
theorem jetKernelChartTruncate_error_norm
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) (N : ℕ)
    (K : JetKernelTreeFiniteSpace p Q) :
    ‖K - jetKernelChartTruncate p Q N K‖ =
      ((K.val.truncationTail N).normAt Q.κ Q.ρ Q.s).toReal := by
  have he : K.val.add ((K.val.truncate N).smul (-1)) = K.val.truncationTail N := by
    apply JetKernel.ext_value
    funext n a x
    change _ + (-1 : ℂ) * (if _ then _ else 0) = (if _ then 0 else _)
    split_ifs <;> ring
  change ((K.val.add ((K.val.truncate N).smul (-1))).normAt Q.κ Q.ρ Q.s).toReal = _
  rw [he]

/-- Joint degree/range truncations converge in the full Banach norm,
with no finite-degree or finite-range premise on the endpoint. -/
theorem jetKernelChartTruncate_tendsto
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters)
    (K : JetKernelTreeFiniteSpace p Q) :
    Tendsto (fun N => jetKernelChartTruncate p Q N K) atTop (𝓝 K) := by
  have ht := (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp
    K.property.2.truncationTail_tendsto_zero
  simp only [ENNReal.toReal_zero, Function.comp_def] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  convert ht using 1
  funext N
  rw [norm_sub_rev, jetKernelChartTruncate_error_norm]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.truncate_normAt_le`

```lean
theorem JetKernel.truncate_normAt_le {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (N: ℕ) (κ ρ s: ℝ):
 (K.truncate N).normAt κ ρ s ≤ K.normAt κ ρ s
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.

### `JetKernel.IsIrrelevant.truncate`

```lean
theorem JetKernel.IsIrrelevant.truncate {p: Fin 2 → ℝ × ℝ}
 {K: JetKernel p} (hK: K.IsIrrelevant) (N: ℕ):
 (K.truncate N).IsIrrelevant
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.

### `jetKernelChartTruncateLinear`

```lean
@[expose] noncomputable def jetKernelChartTruncateLinear
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (N: ℕ):
 JetKernelTreeFiniteSpace p Q →ₗ[ℂ] JetKernelTreeFiniteSpace p Q
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.

### `jetKernelChartTruncateLinear_bound`

```lean
theorem jetKernelChartTruncateLinear_bound
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (N: ℕ)
 (K: JetKernelTreeFiniteSpace p Q):
 ‖jetKernelChartTruncateLinear p Q N K‖ ≤ ‖K‖
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.

### `jetKernelChartTruncate`

```lean
@[expose] noncomputable def jetKernelChartTruncate
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (N: ℕ):
 JetKernelTreeFiniteSpace p Q →L[ℂ] JetKernelTreeFiniteSpace p Q
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.

### `jetKernelChartTruncate_error_norm`

```lean
theorem jetKernelChartTruncate_error_norm
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters) (N: ℕ)
 (K: JetKernelTreeFiniteSpace p Q):
 ‖K - jetKernelChartTruncate p Q N K‖ =
 ((K.val.truncationTail N).normAt Q.κ Q.ρ Q.s).toReal
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.

### `jetKernelChartTruncate_tendsto`

```lean
theorem jetKernelChartTruncate_tendsto
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters)
 (K: JetKernelTreeFiniteSpace p Q):
 Tendsto (fun N => jetKernelChartTruncate p Q N K) atTop (𝓝 K)
```

Quantifiers and hypotheses: every displayed binder, in its displayed order;
ambient `E`, `p`, and `Q` have the module variable types above.
Conclusion: the complete type after the final binder colon.
-/
