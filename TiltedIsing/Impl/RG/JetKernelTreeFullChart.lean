-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeCompleteChart
import Mathlib.Tactic

/-! # Complete finite kernel chart including the relevant sectors

The beta readout acts on untrimmed kernels. This Banach chart retains
those sectors, with the same actual weighted kernel norm.
-/

public section
open Classical Filter
open scoped BigOperators Topology
namespace TiltedIsing.Impl.RG

/-- All finite kernels form a complex submodule. -/
@[expose] def jetKernelTreeFullSubmodule (p : Fin 2 → ℝ × ℝ)
    (Q : JetKernelTreeNormParameters) : Submodule ℂ (JetKernel p) where
  carrier := {K | K.FiniteAt Q.κ Q.ρ Q.s}
  zero_mem' := by
    change (JetKernel.zero p).normAt _ _ _ < ⊤
    rw [JetKernel.zero_normAt]
    exact ENNReal.zero_lt_top
  add_mem' := fun hK hL => hK.add hL Q.scale_pos.le
  smul_mem' := fun c _ hK => hK.smul c

/-- The complete finite-norm carrier at one scale, including the relevant sectors. -/
abbrev JetKernelTreeFullSpace (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :=
  ↥(jetKernelTreeFullSubmodule p Q)

noncomputable instance (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    Norm (JetKernelTreeFullSpace p Q) := ⟨fun K => (K.val.normAt Q.κ Q.ρ Q.s).toReal⟩

/-- The exact concrete kernel norm supplies a separated normed-space core. -/
theorem jetKernelTreeFullSpaceCore (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    NormedSpace.Core ℂ (JetKernelTreeFullSpace p Q) where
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
    NormedAddCommGroup (JetKernelTreeFullSpace p Q) :=
  NormedAddCommGroup.ofCore (jetKernelTreeFullSpaceCore p Q)

noncomputable instance (p : Fin 2 → ℝ × ℝ) (Q : JetKernelTreeNormParameters) :
    NormedSpace ℂ (JetKernelTreeFullSpace p Q) :=
  NormedSpace.ofCore (jetKernelTreeFullSpaceCore p Q)

/-- A norm-summable family has finite total extended kernel norm. -/
theorem jetKernelTreeFullSpace_sum_normAt
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    {I : Type*} (u : I → JetKernelTreeFullSpace p Q)
    (hu : Summable (fun i => ‖u i‖)) :
    (∑' i, (u i).val.normAt Q.κ Q.ρ Q.s) = ENNReal.ofReal (∑' i, ‖u i‖) := by
  have hn i : (u i).val.normAt Q.κ Q.ρ Q.s = ENNReal.ofReal ‖u i‖ :=
    (ENNReal.ofReal_toReal (u i).property.ne).symm
  simp_rw [hn]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun i => norm_nonneg (u i)) hu).symm

/-- Absolute kernel series converge to their coefficientwise sum in
the concrete chart norm. -/
theorem jetKernelTreeFullSpace_series_tendsto
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters)
    (u : ℕ → JetKernelTreeFullSpace p Q)
    (hu : Summable (fun i => ‖u i‖)) :
    ∃ a : JetKernelTreeFullSpace p Q,
      Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 a) := by
  let K := fun i => (u i).val
  have htotal := jetKernelTreeFullSpace_sum_normAt Q u hu
  have hf : (∑' i, (K i).normAt Q.κ Q.ρ Q.s) < ⊤ := by
    rw [show (∑' i, (K i).normAt Q.κ Q.ρ Q.s) = _ from htotal]
    exact ENNReal.ofReal_lt_top
  let a : JetKernelTreeFullSpace p Q := ⟨JetKernel.tsum K,
    (JetKernel.tsum_normAt_le K Q.κ Q.ρ Q.s).trans_lt hf⟩
  have hcoeff := jetKernelTree_coefficient_summable_all K Q.κ Q.ρ Q.s
    Q.rho_pos Q.scale_pos hf
  have he (N : ℕ) : (a - ∑ i ∈ Finset.range N, u i).val =
      JetKernel.tsum (fun i => K (i + N)) := by
    apply JetKernel.ext_value
    funext n α x
    let ev : JetKernelTreeFullSpace p Q →+ ℂ :=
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
    have hsum := jetKernelTreeFullSpace_sum_normAt Q (fun i => u (i + N)) huN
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
noncomputable instance jetKernelTreeFullSpace_complete
    {p : Fin 2 → ℝ × ℝ} (Q : JetKernelTreeNormParameters) :
    CompleteSpace (JetKernelTreeFullSpace p Q) :=
  NormedAddCommGroup.completeSpace_of_summable_imp_tendsto
    (jetKernelTreeFullSpace_series_tendsto Q)

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelTreeFullSpaceCore`

```lean
theorem jetKernelTreeFullSpaceCore (p: Fin 2 → ℝ × ℝ) (Q: JetKernelTreeNormParameters):
 NormedSpace.Core ℂ (JetKernelTreeFullSpace p Q)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetKernelTreeFullSpace_sum_normAt`

```lean
theorem jetKernelTreeFullSpace_sum_normAt
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters)
 {I: Type*} (u: I → JetKernelTreeFullSpace p Q)
 (hu: Summable (fun i => ‖u i‖)):
 (∑' i, (u i).val.normAt Q.κ Q.ρ Q.s) = ENNReal.ofReal (∑' i, ‖u i‖)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetKernelTreeFullSpace_series_tendsto`

```lean
theorem jetKernelTreeFullSpace_series_tendsto
 {p: Fin 2 → ℝ × ℝ} (Q: JetKernelTreeNormParameters)
 (u: ℕ → JetKernelTreeFullSpace p Q)
 (hu: Summable (fun i => ‖u i‖)):
 ∃ a: JetKernelTreeFullSpace p Q,
 Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 a)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
