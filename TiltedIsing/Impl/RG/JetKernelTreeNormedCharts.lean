-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
public import TiltedIsing.Impl.RG.JetKernelFlowStatements
import Mathlib.Tactic

/-! # Normed charts on all finite irrelevant kernels
 The chart is the identity on
the finite-norm irrelevant submodule, with its exact norm, at positive
scale and positive degree reserve. There is no degree or range cutoff.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Positive norm parameters; the spatial exponential parameter is unrestricted. -/
structure JetKernelTreeNormParameters where
  κ : ℝ
  ρ : ℝ
  s : ℝ
  rho_pos : 0 < ρ
  scale_pos : 0 < s

/-- All finite irrelevant kernels form a complex submodule. -/
@[expose] def jetKernelTreeFiniteSubmodule (p : Fin 2 → ℝ × ℝ)
    (Q : JetKernelTreeNormParameters) : Submodule ℂ (JetKernel p) where
  carrier := {K | K.IsIrrelevant ∧ K.FiniteAt Q.κ Q.ρ Q.s}
  zero_mem' := ⟨(jetKernelTreeIrrelevantSubmodule p).zero_mem,
    by change (JetKernel.zero p).normAt _ _ _ < ⊤; rw [JetKernel.zero_normAt]; exact ENNReal.zero_lt_top⟩
  add_mem' := fun hK hL => ⟨(jetKernelTreeIrrelevantSubmodule p).add_mem hK.1 hL.1,
    hK.2.add hL.2 Q.scale_pos.le⟩
  smul_mem' := fun c _ hK => ⟨(jetKernelTreeIrrelevantSubmodule p).smul_mem c hK.1,
    hK.2.smul c⟩

/-- The complete finite-norm carrier at one scale, without a truncation. -/
abbrev JetKernelTreeFiniteSpace (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :=
  ↥(jetKernelTreeFiniteSubmodule p Q)

noncomputable instance (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    Norm (JetKernelTreeFiniteSpace p Q) := ⟨fun K => (K.val.normAt Q.κ Q.ρ Q.s).toReal⟩

/-- The exact concrete kernel norm supplies a separated normed-space core. -/
theorem jetKernelTreeFiniteSpaceCore (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    NormedSpace.Core ℂ (JetKernelTreeFiniteSpace p Q) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c K := by
    change ((K.val.smul c).normAt Q.κ Q.ρ Q.s).toReal = _
    rw [JetKernel.smul_normAt, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (norm_nonneg _)]
    rfl
  norm_triangle K L := by
    change ((K.val.add L.val).normAt Q.κ Q.ρ Q.s).toReal ≤
      (K.val.normAt Q.κ Q.ρ Q.s).toReal + (L.val.normAt Q.κ Q.ρ Q.s).toReal
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨K.property.2.ne, L.property.2.ne⟩)
      (K.val.add_normAt_le L.val Q.κ Q.ρ Q.s Q.scale_pos.le)).trans_eq
        (ENNReal.toReal_add K.property.2.ne L.property.2.ne)
  norm_eq_zero_iff K := by
    constructor
    · intro h
      have hn : K.val.normAt Q.κ Q.ρ Q.s = 0 :=
        by
          rw [← ENNReal.ofReal_toReal K.property.2.ne]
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
    NormedAddCommGroup (JetKernelTreeFiniteSpace p Q) :=
  NormedAddCommGroup.ofCore (jetKernelTreeFiniteSpaceCore p Q)

noncomputable instance (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    NormedSpace ℂ (JetKernelTreeFiniteSpace p Q) :=
  NormedSpace.ofCore (jetKernelTreeFiniteSpaceCore p Q)

/-- The required isometric, linear, onto chart exists on the entire
finite irrelevant kernel carrier, at every positive scale. -/
@[expose] noncomputable def jetKernelTreeNormedChart
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    JetFlowNormedChart (JetKernelTreeFiniteSpace p Q) p Q.κ Q.ρ Q.s where
  kernel := Subtype.val
  injective := Subtype.val_injective
  irrelevant K := K.property.1
  norm_eq K := (ENNReal.ofReal_toReal K.property.2.ne).symm
  onto K hI hK := ⟨⟨K, hI, hK⟩, rfl⟩
  map_zero := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- Parameters of the actual h-th flow space, with the original scale. -/
@[expose] noncomputable def jetKernelTreeFlowNormParameters
    (C : JetFlowConstants) (D : InfraredShellData) (h : ℕ) :
    JetKernelTreeNormParameters where
  κ := C.κ
  ρ := C.ρ
  s := infraredScale D h
  rho_pos := lt_of_lt_of_le zero_lt_one C.rho_ge_one
  scale_pos := div_pos D.dStar.property (by positivity)

/-- The scale-dependent spaces accepted by the exact statement. -/
abbrev JetKernelTreeFlowSpace (p : Fin 2 → ℝ × ℝ)
    (C : JetFlowConstants) (D : InfraredShellData) (h : ℕ) :=
  JetKernelTreeFiniteSpace p (jetKernelTreeFlowNormParameters C D h)

/-- A genuine chart family for the canonical flow statement, at every scale. -/
@[expose] noncomputable def jetKernelTreeFlowChart (p : Fin 2 → ℝ × ℝ)
    (C : JetFlowConstants) (D : InfraredShellData) (h : ℕ) :
    JetFlowNormedChart (JetKernelTreeFlowSpace p C D h) p C.κ C.ρ (infraredScale D h) :=
  jetKernelTreeNormedChart p (jetKernelTreeFlowNormParameters C D h)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are assembly helpers or diagnostics, not source-node declarations.

### `jetKernelTreeFiniteSpaceCore`

```lean
theorem jetKernelTreeFiniteSpaceCore (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters):
 NormedSpace.Core ℂ (JetKernelTreeFiniteSpace p Q)
```

Parameters: p is the full Fermi momentum map; Q contains κ, positive ρ, and positive s.

Conclusion: the entire finite irrelevant submodule has a separated complex normed-space core with norm N.toReal.

### `jetKernelTreeNormedChart`

```lean
@[expose] noncomputable def jetKernelTreeNormedChart
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters):
 JetFlowNormedChart (JetKernelTreeFiniteSpace p Q) p Q.κ Q.ρ Q.s
```

Parameters: p and positive norm parameters Q.

Conclusion: JetFlowNormedChart supplies injectivity, irrelevance, exact norm, surjectivity onto every finite irrelevant kernel, and preservation of zero, addition and scalar multiplication.

### `jetKernelTreeFlowChart`

```lean
@[expose] noncomputable def jetKernelTreeFlowChart (p: Fin 2 → ℝ × ℝ)
 (C: JetFlowConstants) (D: InfraredShellData) (h: ℕ):
 JetFlowNormedChart (JetKernelTreeFlowSpace p C D h) p C.κ C.ρ (infraredScale D h)
```

Parameters: p, the prescribed flow constants C, the original shell data D, and any absolute scale h.

Conclusion: the preceding chart at the exact scale infraredScale D h, in the type required by JetFlowProposition2Statement.
-/
