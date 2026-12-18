-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeMarkedScalar
import Mathlib.Tactic

/-!
# The actual reduced family before absorption 

The absorbed recursion is used for value
bounds and the equality recursion before absorption is used for endpoint marks.
Here the actual reduced family's positive norm sum is bounded by that
pre-absorption recursion. Flavor words remain inside each alternating kernel.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The pre-absorption equality solution with the physical constants. -/
@[expose] noncomputable def jetKernelTreePreabsorptionMajorant
    (C : JetFlowConstants) (ε δ : ℝ) (h : ℕ) : ℝ :=
  jetKernelTreeUnabsorbedMajorant
    (jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
      (Real.sqrt C.cΓ / C.ρ) ^ 2)
    (C.cR * (C.c₁ / C.cΓ)) (C.CLoc * ε) (3 * C.cS * δ) h

/-- The pre-absorption solution is nonnegative at every scale. -/
theorem jetKernelTreePreabsorptionMajorant_nonneg (C : JetFlowConstants)
    (ε δ : ℝ) (hδ : 0 ≤ δ) (h : ℕ) :
    0 ≤ jetKernelTreePreabsorptionMajorant C ε δ h := by
  have hcR : 0 ≤ C.cR := by dsimp [JetFlowConstants.cR]; positivity [C.cS_pos, C.mom₁_pos]
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  apply jetKernelTreeUnabsorbedMajorant_nonneg
  · exact add_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity [C.cΓ_pos])
  · positivity [C.c₁_pos, C.cΓ_pos]
  · positivity [C.cS_pos]

/-- Datum by datum positive majorization, before absorption of the mixed
local/irrelevant term. This is the reduced family; the premises are the existing estimates and history bounds. -/
theorem jetKernelTreePositiveFamily_sum_normAt_le_preabsorption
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
      (C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h) ≤ 1) :
    ∀ h ≤ j + 1,
      (∑' t, (jetKernelTreePositiveFamily G D H K₀ h t).normAt C.κ C.ρ
        (infraredScale D h)) ≤ ENNReal.ofReal (jetKernelTreePreabsorptionMajorant C ε δ h) := by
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
      (jetKernelTreePreabsorptionMajorant C ε δ h) (H.localCoefficients h) (H.normalization h)
      C.κ_pos.le (by linarith [C.rho_ge_one]) (div_pos D.dStar.property (by positivity))
      (hδ.trans hδε) (hε.trans (C.epsilon_le.trans (min_le_left _ _))) hcR hCs
      (hA h hj) (hζ h hj) (hreserve h hj) (htrim h hj)
      (jetKernelTreePositiveFamily G D H K₀ h)
      (jetKernelTreePositiveFamily_isIrrelevant G D H K₀ hK₀ h)
      (jetKernelTreePreabsorptionMajorant_nonneg C ε δ hδ h) (ih (by omega)) hnu hv hq hlam
      (hsmall h hj)
    rw [infraredScale_succ]
    convert hb using 1 <;>
      (try dsimp only [jetKernelTreePreabsorptionMajorant, jetKernelTreeUnabsorbedMajorant,
        JetFlowConstants.CLoc]) <;> congr 1 <;> ring

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelTreePreabsorptionMajorant_nonneg`

```lean
theorem jetKernelTreePreabsorptionMajorant_nonneg (C: JetFlowConstants)
 (ε δ : ℝ) (hδ : 0 ≤ δ) (h: ℕ):
 0 ≤ jetKernelTreePreabsorptionMajorant C ε δ h
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetKernelTreePositiveFamily_sum_normAt_le_preabsorption`

```lean
theorem jetKernelTreePositiveFamily_sum_normAt_le_preabsorption
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants)
 (G: JetKernelIntegration p) (D: InfraredShellData) (H: JetKernelPrescribedHistory)
 {I₀ : Type*} (K₀ : I₀ → JetKernel p) (hK₀ : ∀ i, (K₀ i).IsIrrelevant)
 (j: ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀)
 (hinit: (∑' i, (K₀ i).normAt C.κ C.ρ (infraredScale D 0)) ≤
 ENNReal.ofReal (3 * C.cS * δ))
 (hA: ∀ h ≤ j, G.OneStepEstimate h C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ
 jetKernelOneStepSelfConstant ε (H.normalization h))
 (hζ : ∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε)
 (hreserve: ∀ h ≤ j, (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1)
 (htrim: ∀ h ≤ j, ∀ K: JetKernel p,
 (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D h / 2) ≤
 ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
 (hloc: ∀ h ≤ j, ((H.localCoefficients h).magnitude: ℝ) ≤ ε)
 (hsmall: ∀ h ≤ j, (C.c₁ / C.cΓ) *
 (C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h) ≤ 1):
 ∀ h ≤ j + 1,
 (∑' t, (jetKernelTreePositiveFamily G D H K₀ h t).normAt C.κ C.ρ
 (infraredScale D h)) ≤ ENNReal.ofReal (jetKernelTreePreabsorptionMajorant C ε δ h)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
