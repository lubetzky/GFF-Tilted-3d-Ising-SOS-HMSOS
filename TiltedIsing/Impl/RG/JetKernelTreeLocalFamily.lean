-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeMajorant
public import TiltedIsing.Impl.RG.JetKernelLocalBound
public import TiltedIsing.Impl.RG.JetKernelSeries
import Mathlib.Tactic

/-!
# The local leaves in the corrected positive tree recursion

Theorem 5.17 [`thm:conditional-renormalized-trees`].
The local leaves are counted separately, before any signed sum. There
are two masses, four slopes and one quartic. This distinction is needed
when inserting an irrelevant tree family into the next shell.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The seven prescribed local leaves at a fixed scale. -/
abbrev JetKernelTreeLocalIndex := Fin 2 ⊕ ((Fin 2 × Fin 2) ⊕ Unit)

/-- Actual endpoint kernels, including the mass scale and slope phase. -/
@[expose] noncomputable def jetKernelTreeLocalLeaf
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients) :
    JetKernelTreeLocalIndex → JetKernel p :=
  Sum.elim
    (fun w => jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * l.nu w))
    (Sum.elim
      (fun wa => jetLocalQuadratic p wa.1 (JetMultiIndex.unit wa.2)
        (Complex.I * l.slope wa.1 wa.2))
      (fun _ => jetLocalQuartic p l.quartic))

/-- The signed local-leaf sum is the source local embedding. -/
theorem jetKernelTreeLocalLeaf_tsum (p : Fin 2 → ℝ × ℝ)
    (s : ℝ) (l : JetLocalCoefficients) :
    JetKernel.tsum (jetKernelTreeLocalLeaf p s l) = JetKernel.localize p s l := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.tsum, jetKernelTreeLocalLeaf, tsum_fintype,
    Fintype.sum_sum_type, JetKernel.localize, JetKernel.add, JetKernel.finSum,
    add_assoc]

/-- Each of the seven leaves is charged individually. Thus this bound
controls the sum of norms, including possible cancellation in the local
embedding. The constant and coefficient threshold precede the family. -/
theorem jetKernelTreeLocalLeaf_sum_normAt_le
    (p : Fin 2 → ℝ × ℝ) (κ ρ s ε : ℝ) (hs : 0 < s)
    (l : JetLocalCoefficients) (hε : 0 ≤ ε)
    (hnu : ∀ w, ‖l.nu w‖ ≤ ε) (hv : ∀ w a, ‖l.slope w a‖ ≤ ε)
    (hq : ‖l.quartic‖ ≤ ε) :
    (∑' i, (jetKernelTreeLocalLeaf p s l i).normAt κ ρ s) ≤
      ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * ε) := by
  let A := ENNReal.ofReal (ρ ^ 2 * ε)
  let B := ENNReal.ofReal (ρ ^ 4 * ε)
  have hN (w : Fin 2) :
      (jetLocalQuadratic p w JetMultiIndex.zero ((s : ℂ) * l.nu w)).normAt κ ρ s ≤ A :=
    (jetLocalMass_normAt_le p w (l.nu w) κ ρ s hs).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hnu w) (sq_nonneg ρ)))
  have hV (wa : Fin 2 × Fin 2) :
      (jetLocalQuadratic p wa.1 (JetMultiIndex.unit wa.2)
        (Complex.I * l.slope wa.1 wa.2)).normAt κ ρ s ≤ A :=
    (jetLocalSlope_normAt_le p wa.1 wa.2 (l.slope wa.1 wa.2) κ ρ s hs).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hv wa.1 wa.2) (sq_nonneg ρ)))
  have hQ : (jetLocalQuartic p l.quartic).normAt κ ρ s ≤ B :=
    (jetLocalQuartic_normAt_le p l.quartic κ ρ s hs).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hq (by positivity)))
  calc
    _ ≤ (∑ _ : Fin 2, A) + ((∑ _ : Fin 2 × Fin 2, A) + B) := by
      simp only [tsum_fintype, Fintype.sum_sum_type, jetKernelTreeLocalLeaf,
        Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique]
      exact add_le_add (Finset.sum_le_sum (fun w _ => hN w))
        (add_le_add (Finset.sum_le_sum (fun wa _ => hV wa)) hQ)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
      norm_num only [Nat.reduceMul]
      change 2 * ENNReal.ofReal (ρ ^ 2 * ε) +
        (4 * ENNReal.ofReal (ρ ^ 2 * ε) + ENNReal.ofReal (ρ ^ 4 * ε)) = _
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- Insert local leaves and an arbitrary irrelevant child family once.
The sum index, rather than addition of kernels, retains the positive
tree mass needed for the subsequent multilinear expansion. -/
@[expose] noncomputable def jetKernelTreeInputFamily {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (s : ℝ) (l : JetLocalCoefficients)
    (K : I → JetKernel p) : JetKernelTreeLocalIndex ⊕ I → JetKernel p :=
  Sum.elim (jetKernelTreeLocalLeaf p s l) K

/-- The full INPUT majorant, before a vertex is
applied. The irrelevant family can be any selected or marked family;
this helper does not assume a flow/tree expansion identity. -/
theorem jetKernelTreeInputFamily_sum_normAt_le {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (s : ℝ) (l : JetLocalCoefficients)
    (K : I → JetKernel p) (κ ρ ε : ℝ) (hs : 0 < s) (hε : 0 ≤ ε)
    (hnu : ∀ w, ‖l.nu w‖ ≤ ε) (hv : ∀ w a, ‖l.slope w a‖ ≤ ε)
    (hq : ‖l.quartic‖ ≤ ε) :
    (∑' i, (jetKernelTreeInputFamily s l K i).normAt κ ρ s) ≤
      ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * ε) + ∑' i, (K i).normAt κ ρ s := by
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  exact add_le_add (jetKernelTreeLocalLeaf_sum_normAt_le
    p κ ρ s ε hs l hε hnu hv hq) le_rfl

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreeLocalLeaf_tsum`

```lean
theorem jetKernelTreeLocalLeaf_tsum (p : Fin 2 → ℝ × ℝ)
    (s : ℝ) (l : JetLocalCoefficients) :
    JetKernel.tsum (jetKernelTreeLocalLeaf p s l) = JetKernel.localize p s l
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeLocalLeaf_sum_normAt_le`

```lean
theorem jetKernelTreeLocalLeaf_sum_normAt_le
    (p : Fin 2 → ℝ × ℝ) (κ ρ s ε : ℝ) (hs : 0 < s)
    (l : JetLocalCoefficients) (hε : 0 ≤ ε)
    (hnu : ∀ w, ‖l.nu w‖ ≤ ε) (hv : ∀ w a, ‖l.slope w a‖ ≤ ε)
    (hq : ‖l.quartic‖ ≤ ε) :
    (∑' i, (jetKernelTreeLocalLeaf p s l i).normAt κ ρ s) ≤
      ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * ε)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeInputFamily_sum_normAt_le`

```lean
theorem jetKernelTreeInputFamily_sum_normAt_le {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (s : ℝ) (l : JetLocalCoefficients)
    (K : I → JetKernel p) (κ ρ ε : ℝ) (hs : 0 < s) (hε : 0 ≤ ε)
    (hnu : ∀ w, ‖l.nu w‖ ≤ ε) (hv : ∀ w a, ‖l.slope w a‖ ≤ ε)
    (hq : ‖l.quartic‖ ≤ ε) :
    (∑' i, (jetKernelTreeInputFamily s l K i).normAt κ ρ s) ≤
      ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * ε) + ∑' i, (K i).normAt κ ρ s
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
