-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeNormedCharts
public import TiltedIsing.Impl.RG.JetKernelTreeSeriesAlgebra
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Tactic

/-!
# Completeness of the full finite irrelevant kernel chart

Absolute kernel series converge in the
actual norm, without a degree or range cutoff and without passing to
a larger completion. This permits Banach-valued normal series arguments.
-/

public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG

/-- A norm-summable family has finite total extended kernel norm. -/
theorem jetKernelTreeFiniteSpace_sum_normAt
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    {I : Type*} (u : I → JetKernelTreeFiniteSpace p Q)
    (hu : Summable (fun i => ‖u i‖)) :
    (∑' i, (u i).val.normAt Q.κ Q.ρ Q.s) = ENNReal.ofReal (∑' i, ‖u i‖) := by
  have hn i : (u i).val.normAt Q.κ Q.ρ Q.s = ENNReal.ofReal ‖u i‖ :=
    (ENNReal.ofReal_toReal (u i).property.2.ne).symm
  simp_rw [hn]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (u i)) hu).symm

/-- Absolute kernel series converge to their coefficientwise sum in
the concrete chart norm. -/
theorem jetKernelTreeFiniteSpace_series_tendsto
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    (u : ℕ → JetKernelTreeFiniteSpace p Q)
    (hu : Summable (fun i => ‖u i‖)) :
    ∃ a : JetKernelTreeFiniteSpace p Q,
      Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 a) := by
  let K := fun i => (u i).val
  have htotal := jetKernelTreeFiniteSpace_sum_normAt Q u hu
  have hf : (∑' i, (K i).normAt Q.κ Q.ρ Q.s) < ⊤ := by
    rw [show (∑' i, (K i).normAt Q.κ Q.ρ Q.s) = _ from htotal]
    exact ENNReal.ofReal_lt_top
  let a : JetKernelTreeFiniteSpace p Q := ⟨JetKernel.tsum K,
    JetKernel.IsIrrelevant.tsum (fun i => (u i).property.1),
    (JetKernel.tsum_normAt_le K Q.κ Q.ρ Q.s).trans_lt hf⟩
  have hcoeff := jetKernelTree_coefficient_summable_all K Q.κ Q.ρ Q.s
    Q.rho_pos Q.scale_pos hf
  have he (N : ℕ) : (a - ∑ i ∈ Finset.range N, u i).val =
      JetKernel.tsum (fun i => K (i + N)) := by
    apply JetKernel.ext_value
    funext n α x
    let ev : JetKernelTreeFiniteSpace p Q →+ ℂ :=
      { toFun := fun v => v.val.value n α x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change ev (a - ∑ i ∈ Finset.range N, u i) = ∑' i, (K (i + N)).value n α x
    rw [map_sub, map_sum]
    change (∑' i, (K i).value n α x) -
      (∑ i ∈ Finset.range N, (K i).value n α x) = _
    apply sub_eq_iff_eq_add.mpr
    simpa only [add_comm] using ((hcoeff n α x).sum_add_tsum_nat_add N).symm
  have ht (N : ℕ) : ‖a - ∑ i ∈ Finset.range N, u i‖ ≤ ∑' i, ‖u (i + N)‖ := by
    have huN : Summable (fun i => ‖u (i + N)‖) := (summable_nat_add_iff N).mpr hu
    have hsum := jetKernelTreeFiniteSpace_sum_normAt Q (fun i => u (i + N)) huN
    change ((a - ∑ i ∈ Finset.range N, u i).val.normAt Q.κ Q.ρ Q.s).toReal ≤ _
    rw [he N]
    have hb := JetKernel.tsum_normAt_le (fun i => K (i + N)) Q.κ Q.ρ Q.s
    change _ ≤ (∑' i, (u (i + N)).val.normAt Q.κ Q.ρ Q.s) at hb
    rw [hsum] at hb
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
      (ENNReal.toReal_ofReal (tsum_nonneg (fun _ => norm_nonneg _)))
  refine ⟨a, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_sum_nat_add (fun i => ‖u i‖))
  intro N
  rw [norm_sub_rev]
  exact ht N

/-- The entire chart, at the exact weighted norm, is a Banach space. -/
noncomputable instance jetKernelTreeFiniteSpace_complete
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) :
    CompleteSpace (JetKernelTreeFiniteSpace p Q) :=
  NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
    (jetKernelTreeFiniteSpace_series_tendsto Q)

end TiltedIsing.Impl.RG

/-!
## Verbatim chart statements

### `jetKernelTreeFiniteSpace_sum_normAt`

```lean
theorem jetKernelTreeFiniteSpace_sum_normAt
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters)
 {I: Type*} (u: I → JetKernelTreeFiniteSpace p Q)
 (hu: Summable (fun i => ‖u i‖)):
 (∑' i, (u i).val.normAt Q.κ Q.ρ Q.s) = ENNReal.ofReal (∑' i, ‖u i‖)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the complete proposition after the final binder.
Source mapping: the preceding docstring; internal analytic infrastructure.

### `jetKernelTreeFiniteSpace_series_tendsto`

```lean
theorem jetKernelTreeFiniteSpace_series_tendsto
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters)
 (u: ℕ → JetKernelTreeFiniteSpace p Q)
 (hu: Summable (fun i => ‖u i‖)):
 ∃ a: JetKernelTreeFiniteSpace p Q,
 Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 a)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the complete proposition after the final binder.
Source mapping: the preceding docstring; internal analytic infrastructure.

### `jetKernelTreeFiniteSpace_complete`

```lean
noncomputable instance jetKernelTreeFiniteSpace_complete
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters):
 CompleteSpace (JetKernelTreeFiniteSpace p Q)
```

Parameters: the flavor momenta p and positive norm parameters Q.
Conclusion: completeness of the entire finite irrelevant chart at its actual norm.
-/
