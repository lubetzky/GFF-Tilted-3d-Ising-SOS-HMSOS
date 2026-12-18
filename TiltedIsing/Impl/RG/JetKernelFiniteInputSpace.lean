-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelConcreteMultilinear
public import TiltedIsing.Impl.RG.JetKernelTreeNormedCharts
import Mathlib.Tactic

/-! # The normed carrier for complete one-step inputs

Theorem 5.17 [`thm:conditional-renormalized-trees`]. This carrier includes local endpoints;
its norm is the full kernel norm, without a degree or range cutoff.
-/

public section
namespace TiltedIsing.Impl.RG

/-- All finite-norm inputs, with no irrelevance restriction. -/
abbrev JetKernelFiniteInputSpace (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :=
  ↥(jetKernelFiniteInputSubmodule p Q.κ Q.ρ Q.s Q.scale_pos.le)

noncomputable instance (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    Norm (JetKernelFiniteInputSpace p Q) := ⟨fun K => (K.val.normAt Q.κ Q.ρ Q.s).toReal⟩

/-- The exact concrete kernel norm supplies a separated normed-space core. -/
theorem jetKernelFiniteInputSpaceCore (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    NormedSpace.Core ℂ (JetKernelFiniteInputSpace p Q) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c K := by
    change ((K.val.smul c).normAt Q.κ Q.ρ Q.s).toReal = _
    rw [JetKernel.smul_normAt, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (norm_nonneg _)]
    rfl
  norm_triangle K L := by
    change ((K.val.add L.val).normAt Q.κ Q.ρ Q.s).toReal ≤
      (K.val.normAt Q.κ Q.ρ Q.s).toReal + (L.val.normAt Q.κ Q.ρ Q.s).toReal
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨K.property.ne, L.property.ne⟩)
      (K.val.add_normAt_le L.val Q.κ Q.ρ Q.s Q.scale_pos.le)).trans_eq
        (ENNReal.toReal_add K.property.ne L.property.ne)
  norm_eq_zero_iff K := by
    constructor
    · intro h
      have hn : K.val.normAt Q.κ Q.ρ Q.s = 0 :=
        by
          rw [← ENNReal.ofReal_toReal K.property.ne]
          change ENNReal.ofReal ‖K‖ = 0
          rw [h, ENNReal.ofReal_zero]
      apply Subtype.ext
      apply JetKernel.ext_value
      funext n a x
      exact K.val.value_eq_zero_of_normAt_eq_zero Q.κ Q.ρ Q.s
        Q.rho_pos Q.scale_pos hn n a x
    · intro h
      subst K
      change ((JetKernel.zero p).normAt Q.κ Q.ρ Q.s).toReal = 0
      rw [JetKernel.zero_normAt, ENNReal.toReal_zero]

noncomputable instance (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    NormedAddCommGroup (JetKernelFiniteInputSpace p Q) :=
  NormedAddCommGroup.ofCore (jetKernelFiniteInputSpaceCore p Q)

noncomputable instance (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    NormedSpace ℂ (JetKernelFiniteInputSpace p Q) :=
  NormedSpace.ofCore (jetKernelFiniteInputSpaceCore p Q)

/-- The input norm is exactly the original extended kernel norm. -/
theorem jetKernelFiniteInputSpace_norm_eq {p : Fin 2 → ℝ × ℝ}
    (Q : JetKernelTreeNormParameters) (K : JetKernelFiniteInputSpace p Q) :
    K.val.normAt Q.κ Q.ρ Q.s = ENNReal.ofReal ‖K‖ :=
  (ENNReal.ofReal_toReal K.property.ne).symm

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `jetKernelFiniteInputSpaceCore`

```lean
theorem jetKernelFiniteInputSpaceCore (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters):
 NormedSpace.Core ℂ (JetKernelFiniteInputSpace p Q)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelFiniteInputSpace_norm_eq`

```lean
theorem jetKernelFiniteInputSpace_norm_eq {p: Fin 2 → ℝ × ℝ}
 (Q: JetKernelTreeNormParameters) (K: JetKernelFiniteInputSpace p Q):
 K.val.normAt Q.κ Q.ρ Q.s = ENNReal.ofReal ‖K‖
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
