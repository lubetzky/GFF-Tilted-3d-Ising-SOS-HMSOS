-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreePositiveRecursion
import Mathlib.Tactic

/-!
# Iterating the positive trimmed-root family
 The recursive index is
independent of the kernel values. It retains every arity, vertex datum
and ordered child tuple. Local zero terms have been omitted as described
in `JetKernelTreePositiveRecursion`; no identification with the old
color-indexed `RenormalizedTree` is asserted here.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Finite-depth positive tree indices; the depth is the absolute scale. -/
@[expose] def JetKernelTreePositiveIndex {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (I₀ : Type*) : ℕ → Type _
  | 0 => I₀
  | h + 1 => JetKernelTreePositiveStepIndex G h (JetKernelTreePositiveIndex G I₀ h)

/-- Recursive signed kernels on the expanded indices. Every internal
output is trimmed, while its child choices include prescribed locals. -/
@[expose] noncomputable def jetKernelTreePositiveFamily {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData) (H : JetKernelPrescribedHistory)
    {I₀ : Type*} (K₀ : I₀ → JetKernel p) :
    (h : ℕ) → JetKernelTreePositiveIndex G I₀ h → JetKernel p
  | 0 => K₀
  | h + 1 => jetKernelTreePositiveStepTerm G D h (jetKernelTreePositiveFamily G D H K₀ h)
      (infraredScale D h) (H.localCoefficients h) (H.normalization h)

/-- Irrelevance is established separately for every term, before any
positive or signed infinite family is summed. -/
theorem jetKernelTreePositiveFamily_isIrrelevant {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData) (H : JetKernelPrescribedHistory)
    {I₀ : Type*} (K₀ : I₀ → JetKernel p) (hK₀ : ∀ i, (K₀ i).IsIrrelevant) :
    ∀ h t, (jetKernelTreePositiveFamily G D H K₀ h t).IsIrrelevant := by
  intro h
  induction h with
  | zero => exact hK₀
  | succ h ih =>
    rintro (t | (t | t))
    · exact (ih t).normalize (H.normalization h)
    · exact ((G.self h t.1
        (jetKernelTreePositiveFamily G D H K₀ h t.2)).normalize
          (H.normalization h)).trim_isIrrelevant D (h + 1)
    · exact (jetKernelTreeBranchingTerm G h
        (jetKernelTreeInputFamily (infraredScale D h) (H.localCoefficients h)
          (jetKernelTreePositiveFamily G D H K₀ h)) (H.normalization h) t).trim_isIrrelevant
            D (h + 1)

/-- Nonnegativity of the equality majorant, including the zero-input
case. This is a numerical fact, not a norm or flow hypothesis. -/
theorem jetKernelTreeScalarMajorant_nonneg (C : JetFlowConstants)
    (ε δ : ℝ) (hδ : 0 ≤ δ) : ∀ h, 0 ≤ jetKernelTreeScalarMajorant C ε δ h := by
  have hCS : 0 ≤ C.cS := C.cS_pos.le
  have hcR : 0 < C.cR := by
    dsimp [JetFlowConstants.cR]
    exact mul_pos (mul_pos (by norm_num) C.cS_pos)
      (lt_max_of_lt_left C.mom₁_pos)
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hlam : 0 ≤ C.c₁ / C.cΓ := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  have hcarry : 0 ≤ jetFlowCarryDecay := Real.rpow_nonneg (by norm_num) _
  intro h
  induction h with
  | zero => change 0 ≤ 3 * C.cS * δ; positivity
  | succ h ih =>
    change 0 ≤ (jetFlowCarryDecay + _ + _ * jetKernelTreeScalarMajorant C ε δ h) *
      jetKernelTreeScalarMajorant C ε δ h + _
    positivity

/-- A complete finite-depth expanded family is dominated by equality
in the irrelevant scalar recursion. The three analytic hypotheses are
the datum estimate, the trimming estimate, and the prescribed history.
`hsmall` is only a numerical condition on the equality scalar solution.
There is no assumed tree mass estimate or flow/tree identity. -/
theorem jetKernelTreePositiveFamily_sum_normAt_le_majorant
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (G : JetKernelIntegration p) (D : InfraredShellData) (H : JetKernelPrescribedHistory)
    {I₀ : Type*} (K₀ : I₀ → JetKernel p) (hK₀ : ∀ i, (K₀ i).IsIrrelevant)
    (j : ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀)
    (hinit : (∑' i, (K₀ i).normAt C.κ C.ρ (infraredScale D 0)) ≤
      ENNReal.ofReal (3 * C.cS * δ))
    (hA : ∀ h ≤ j, G.OneStepEstimate h C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ
      jetKernelOneStepSelfConstant ε (H.normalization h))
    (hζ : ∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε)
    (hreserve : ∀ h ≤ j, (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1)
    (htrim : ∀ h ≤ j, ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D h / 2) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
    (hloc : ∀ h ≤ j, ((H.localCoefficients h).magnitude : ℝ) ≤ ε)
    (hsmall : ∀ h ≤ j, (C.c₁ / C.cΓ) *
      (C.CLoc * ε + jetKernelTreeScalarMajorant C ε δ h) ≤ 1) :
    ∀ h ≤ j + 1,
      (∑' t, (jetKernelTreePositiveFamily G D H K₀ h t).normAt C.κ C.ρ
        (infraredScale D h)) ≤ ENNReal.ofReal (jetKernelTreeScalarMajorant C ε δ h) := by
  have hcR : 0 ≤ C.cR := by
    dsimp [JetFlowConstants.cR]
    exact (mul_pos (mul_pos (by norm_num) C.cS_pos)
      (lt_max_of_lt_left C.mom₁_pos)).le
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have hlam : 0 ≤ C.c₁ / C.cΓ := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  intro h
  induction h with
  | zero => intro _; exact hinit
  | succ h ih =>
    intro hh
    have hj : h ≤ j := by omega
    have hl := hloc h hj
    have hnu (w : Fin 2) : ‖(H.localCoefficients h).nu w‖ ≤ ε := by
      have ht := Finset.le_sup (s := Finset.univ)
        (f := fun w : Fin 2 => ‖(H.localCoefficients h).nu w‖₊) (Finset.mem_univ w)
      exact (show ‖(H.localCoefficients h).nu w‖ ≤
        ((H.localCoefficients h).magnitude : ℝ) by
          exact_mod_cast ht.trans ((le_max_left _ _).trans (le_max_left _ _))).trans hl
    have hv (w a : Fin 2) : ‖(H.localCoefficients h).slope w a‖ ≤ ε := by
      have ht := Finset.le_sup (s := Finset.univ)
        (f := fun wa : Fin 2 × Fin 2 => ‖(H.localCoefficients h).slope wa.1 wa.2‖₊)
        (Finset.mem_univ (w,a))
      exact (show ‖(H.localCoefficients h).slope w a‖ ≤
        ((H.localCoefficients h).magnitude : ℝ) by
          exact_mod_cast ht.trans ((le_max_right _ _).trans (le_max_left _ _))).trans hl
    have hq : ‖(H.localCoefficients h).quartic‖ ≤ ε := by
      apply le_trans _ hl
      exact_mod_cast le_max_right
        (max (Finset.univ.sup (fun w : Fin 2 => ‖(H.localCoefficients h).nu w‖₊))
          (Finset.univ.sup (fun wa : Fin 2 × Fin 2 =>
            ‖(H.localCoefficients h).slope wa.1 wa.2‖₊)))
        ‖(H.localCoefficients h).quartic‖₊
    have hb := jetKernelTreePositiveStepTerm_sum_normAt_le G D h
      C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ jetKernelOneStepSelfConstant ε C.cR
      (jetKernelTreeScalarMajorant C ε δ h) (H.localCoefficients h) (H.normalization h)
      C.κ_pos.le (by linarith [C.rho_ge_one]) (div_pos D.dStar.property (by positivity))
      (hδ.trans hδε) (hε.trans (C.epsilon_le.trans (min_le_left _ _))) hcR hCs
      (hA h hj) (hζ h hj) (hreserve h hj) (htrim h hj)
      (jetKernelTreePositiveFamily G D H K₀ h)
      (jetKernelTreePositiveFamily_isIrrelevant G D H K₀ hK₀ h)
      (jetKernelTreeScalarMajorant_nonneg C ε δ hδ h) (ih (by omega)) hnu hv hq hlam
      (hsmall h hj)
    rw [infraredScale_succ]
    apply hb.trans
    apply ENNReal.ofReal_le_ofReal
    exact jetSharpScalar_step _ _ _ _ _ _ _ _ hcR hlam (le_refl _)

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreePositiveFamily_isIrrelevant`

```lean
theorem jetKernelTreePositiveFamily_isIrrelevant {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData) (H : JetKernelPrescribedHistory)
    {I₀ : Type*} (K₀ : I₀ → JetKernel p) (hK₀ : ∀ i, (K₀ i).IsIrrelevant) :
    ∀ h t, (jetKernelTreePositiveFamily G D H K₀ h t).IsIrrelevant
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeScalarMajorant_nonneg`

```lean
theorem jetKernelTreeScalarMajorant_nonneg (C : JetFlowConstants)
    (ε δ : ℝ) (hδ : 0 ≤ δ) : ∀ h, 0 ≤ jetKernelTreeScalarMajorant C ε δ h
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreePositiveFamily_sum_normAt_le_majorant`

```lean
theorem jetKernelTreePositiveFamily_sum_normAt_le_majorant
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (G : JetKernelIntegration p) (D : InfraredShellData) (H : JetKernelPrescribedHistory)
    {I₀ : Type*} (K₀ : I₀ → JetKernel p) (hK₀ : ∀ i, (K₀ i).IsIrrelevant)
    (j : ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀)
    (hinit : (∑' i, (K₀ i).normAt C.κ C.ρ (infraredScale D 0)) ≤
      ENNReal.ofReal (3 * C.cS * δ))
    (hA : ∀ h ≤ j, G.OneStepEstimate h C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ
      jetKernelOneStepSelfConstant ε (H.normalization h))
    (hζ : ∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε)
    (hreserve : ∀ h ≤ j, (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1)
    (htrim : ∀ h ≤ j, ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D h / 2) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
    (hloc : ∀ h ≤ j, ((H.localCoefficients h).magnitude : ℝ) ≤ ε)
    (hsmall : ∀ h ≤ j, (C.c₁ / C.cΓ) *
      (C.CLoc * ε + jetKernelTreeScalarMajorant C ε δ h) ≤ 1) :
    ∀ h ≤ j + 1,
      (∑' t, (jetKernelTreePositiveFamily G D H K₀ h t).normAt C.κ C.ρ
        (infraredScale D h)) ≤ ENNReal.ofReal (jetKernelTreeScalarMajorant C ε δ h)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
