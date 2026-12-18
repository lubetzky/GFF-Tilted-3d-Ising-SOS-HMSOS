-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeJointMoments
public import TiltedIsing.Impl.RG.JetKernelOneStepColorUnitData
import Mathlib.Tactic

/-!
# Summable input masses for the physical primitive families
 Total child norms dominate every fixed
complete-input degree and masked color sector. The bound concerns the
entire child family, including arbitrary degree and spatial tails.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A finite total norm bounds the summed mass in each input degree. -/
theorem jetKernelTree_sum_degreeNorm_lt_top {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) : (∑' i, (K i).degreeNorm κ s n) < ⊤ := by
  let c := ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2))
  have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr
    (mul_pos (pow_pos hρ _) (Real.rpow_pos_of_pos hs _)))
  apply ENNReal.lt_top_of_mul_ne_top_right _ hc
  have hh : c * ∑' i, (K i).degreeNorm κ s n ≤ ∑' i, (K i).normAt κ ρ s := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun i => ENNReal.le_tsum
      (f := fun j : ℕ => ENNReal.ofReal (ρ ^ (j + 2) * s ^ ((j + 2 : ℝ) / 2 - 2)) *
        (K i).degreeNorm κ s j) n)
  exact (hh.trans_lt hK).ne

/-- Each color-masked primitive input mass is summable in the selected
child. This supplies the hypothesis needed to sum complete BBF data
over all independent child choices. -/
theorem jetKernelTree_masked_inputMass_summable {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (mask : (Fin (n + 2) → JetLeg) → Prop) (c : ℂ) :
    Summable (fun i => ((s ^ 2)⁻¹ * ‖c‖) *
      ((K i).maskedDegreeNorm κ s n mask).toReal) := by
  have hd := jetKernelTree_sum_degreeNorm_lt_top K κ ρ s hρ hs hK n
  have hm : (∑' i, (K i).maskedDegreeNorm κ s n mask) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun i => (K i).maskedDegreeNorm_le κ s n mask)).trans_lt hd
  exact (ENNReal.summable_toReal hm.ne).mul_left _

/-- Every selected child belongs to the original finite-norm domain.
No choice of a common degree or spatial cutoff is involved. -/
theorem jetKernelTree_family_finiteAt {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤) (i : I) :
    (K i).FiniteAt κ ρ s := (ENNReal.le_tsum i).trans_lt hK

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTree_sum_degreeNorm_lt_top`

```lean
theorem jetKernelTree_sum_degreeNorm_lt_top {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) : (∑' i, (K i).degreeNorm κ s n) < ⊤
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_masked_inputMass_summable`

```lean
theorem jetKernelTree_masked_inputMass_summable {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (mask : (Fin (n + 2) → JetLeg) → Prop) (c : ℂ) :
    Summable (fun i => ((s ^ 2)⁻¹ * ‖c‖) *
      ((K i).maskedDegreeNorm κ s n mask).toReal)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_family_finiteAt`

```lean
theorem jetKernelTree_family_finiteAt {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤) (i : I) :
    (K i).FiniteAt κ ρ s
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
