-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteInputSpace
public import TiltedIsing.Impl.RG.JetKernelSeries
public import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Tactic

/-!
# Completeness of the full finite input kernel space

Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`].
An absolutely norm-summable series is summed coefficient by coefficient
on the actual kernel carrier. The ENNReal norm estimate proves that its
sum stays in the same finite input space. Tail estimates then give
convergence in its genuine norm. No degree or range truncation is used.
-/

public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG

variable {p : Fin 2 → ℝ × ℝ} {Q : JetKernelTreeNormParameters}

/-- Absolute chart norm convergence implies finite total kernel mass. -/
theorem jetKernelInputChart_sum_normAt_lt_top
    (u : ℕ → JetKernelFiniteInputSpace p Q) (hu : Summable (fun i => ‖u i‖)) :
    (∑' i, (u i).val.normAt Q.κ Q.ρ Q.s) < ⊤ := by
  have he (i : ℕ) : (u i).val.normAt Q.κ Q.ρ Q.s = ENNReal.ofReal ‖u i‖ :=
    jetKernelFiniteInputSpace_norm_eq Q (u i)
  simpa only [he] using hu.tsum_ofReal_lt_top

/-- Sum an absolutely norm-summable sequence on the full kernel carrier. -/
@[expose] noncomputable def jetKernelInputChartSeries
    (u : ℕ → JetKernelFiniteInputSpace p Q) (hu : Summable (fun i => ‖u i‖)) :
    JetKernelFiniteInputSpace p Q :=
  ⟨JetKernel.tsum (fun i => (u i).val),
    (JetKernel.tsum_normAt_le _ Q.κ Q.ρ Q.s).trans_lt
      (jetKernelInputChart_sum_normAt_lt_top u hu)⟩

/-- The actual chart sum is bounded by the sum of its actual input norms. -/
theorem jetKernelInputChartSeries_norm_le
    (u : ℕ → JetKernelFiniteInputSpace p Q) (hu : Summable (fun i => ‖u i‖)) :
    ‖jetKernelInputChartSeries u hu‖ ≤ ∑' i, ‖u i‖ := by
  have hb := JetKernel.tsum_normAt_le (fun i => (u i).val) Q.κ Q.ρ Q.s
  have he (i : ℕ) : (u i).val.normAt Q.κ Q.ρ Q.s = ENNReal.ofReal ‖u i‖ :=
    jetKernelFiniteInputSpace_norm_eq Q (u i)
  simp_rw [he] at hb
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (u i)) hu] at hb
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (tsum_nonneg (fun i => norm_nonneg (u i)))] at hh
  exact hh

/-- Finite partial sums and the coefficientwise infinite tail split the
actual chart series exactly. Coefficient convergence is proved from its
summed norm before the scalar infinite-sum identity is applied. -/
theorem jetKernelInputChartSeries_sum_add_tail
    (u : ℕ → JetKernelFiniteInputSpace p Q) (hu : Summable (fun i => ‖u i‖))
    (N : ℕ) :
    (∑ i ∈ Finset.range N, u i) +
      jetKernelInputChartSeries (fun i => u (i + N)) ((summable_nat_add_iff N).mpr hu) =
      jetKernelInputChartSeries u hu := by
  have heval (s : Finset ℕ) (n : ℕ) (a : Fin n → JetLeg)
      (x : Fin n → ℤ × ℤ) :
      (∑ i ∈ s, u i).val.value n a x = ∑ i ∈ s, (u i).val.value n a x := by
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      change (u i).val.value n a x + _ = _
      rw [ih]
  apply Subtype.ext
  apply JetKernel.ext_value
  funext n a x
  change (∑ i ∈ Finset.range N, u i).val.value n a x +
    (∑' i, (u (i + N)).val.value n a x) = ∑' i, (u i).val.value n a x
  rw [heval]
  have hs : Summable (fun i => (u i).val.value n a x) := by
    rcases n with _ | _ | n
    · simpa only [(u _).val.support 0 a (by omega) x] using summable_zero
    · simpa only [(u _).val.support 1 a (by omega) x] using summable_zero
    · exact JetKernel.coefficient_summable_of_sum_normAt_lt_top _ Q.κ Q.ρ Q.s
        Q.rho_pos Q.scale_pos (jetKernelInputChart_sum_normAt_lt_top u hu) n a x
  exact hs.sum_add_tsum_nat_add N

/-- Norm partial sums converge to the actual untruncated kernel series. -/
theorem jetKernelInputChartSeries_tendsto
    (u : ℕ → JetKernelFiniteInputSpace p Q) (hu : Summable (fun i => ‖u i‖)) :
    Tendsto (fun N => ∑ i ∈ Finset.range N, u i) atTop
      (𝓝 (jetKernelInputChartSeries u hu)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (tendsto_sum_nat_add (fun i => ‖u i‖))
  have he := jetKernelInputChartSeries_sum_add_tail u hu N
  have hd : (∑ i ∈ Finset.range N, u i) - jetKernelInputChartSeries u hu =
      -jetKernelInputChartSeries (fun i => u (i + N)) ((summable_nat_add_iff N).mpr hu) := by
    rw [← he]
    abel
  rw [hd, norm_neg]
  exact jetKernelInputChartSeries_norm_le _ _

/-- The entire finite input kernel chart is a Banach space. -/
noncomputable instance jetKernelInputChartCompleteSpace
    (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    CompleteSpace (JetKernelFiniteInputSpace p Q) :=
  NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
    (fun u hu => ⟨jetKernelInputChartSeries u hu, jetKernelInputChartSeries_tendsto u hu⟩)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These declarations are internal proof ingredients.
No source-node declaration is claimed in this module.

### `jetKernelInputChart_sum_normAt_lt_top`

```lean
theorem jetKernelInputChart_sum_normAt_lt_top
 (u: ℕ → JetKernelFiniteInputSpace p Q) (hu: Summable (fun i => ‖u i‖)):
 (∑' i, (u i).val.normAt Q.κ Q.ρ Q.s) < ⊤
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelInputChartSeries`

```lean
@[expose] noncomputable def jetKernelInputChartSeries
 (u: ℕ → JetKernelFiniteInputSpace p Q) (hu: Summable (fun i => ‖u i‖)):
 JetKernelFiniteInputSpace p Q
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelInputChartSeries_norm_le`

```lean
theorem jetKernelInputChartSeries_norm_le
 (u: ℕ → JetKernelFiniteInputSpace p Q) (hu: Summable (fun i => ‖u i‖)):
 ‖jetKernelInputChartSeries u hu‖ ≤ ∑' i, ‖u i‖
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelInputChartSeries_sum_add_tail`

```lean
theorem jetKernelInputChartSeries_sum_add_tail
 (u: ℕ → JetKernelFiniteInputSpace p Q) (hu: Summable (fun i => ‖u i‖))
 (N: ℕ):
 (∑ i ∈ Finset.range N, u i) +
 jetKernelInputChartSeries (fun i => u (i + N)) ((summable_nat_add_iff N).mpr hu) =
 jetKernelInputChartSeries u hu
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelInputChartSeries_tendsto`

```lean
theorem jetKernelInputChartSeries_tendsto
 (u: ℕ → JetKernelFiniteInputSpace p Q) (hu: Summable (fun i => ‖u i‖)):
 Tendsto (fun N => ∑ i ∈ Finset.range N, u i) atTop
 (𝓝 (jetKernelInputChartSeries u hu))
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

### `jetKernelInputChartCompleteSpace`

```lean
noncomputable instance jetKernelInputChartCompleteSpace
 (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters):
 CompleteSpace (JetKernelFiniteInputSpace p Q)
```

Quantifiers: the displayed binders, and the module variables used by the statement, in order.
Carriers: the full finite kernel spaces and the seven source local coordinates, as displayed.
Hypotheses: precisely the displayed positivity, norm, reserve and small-activity conditions.
Conclusion: the complete type after the last binder colon, including displayed lets.

-/
