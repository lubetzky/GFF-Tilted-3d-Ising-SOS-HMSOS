-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreePositiveFamily
import Mathlib.Tactic

/-!
# A uniform branching radius for the positive tree family
 The smaller radius is
chosen before the history, terminal scale and initial endpoint family.
It eliminates the scale-wise branching smallness hypothesis used in
the preceding induction helper.
-/

public section
open Filter
open scoped Topology
namespace TiltedIsing.Impl.RG

/-- The equality scalar solution itself satisfies the branching reserve
on a smaller polydisc, uniformly in scale and degree. -/
theorem jetKernelTreeScalarMajorant_branching_smallness (C : JetFlowConstants) :
    ∃ η : ℝ, 0 < η ∧ η ≤ C.ε₀ ∧ ∀ ε δ : ℝ,
      0 ≤ δ → δ ≤ ε → ε ≤ η → ∀ h : ℕ,
        (C.c₁ / C.cΓ) * (C.CLoc * ε + jetKernelTreeScalarMajorant C ε δ h) ≤ 1 := by
  let f : ℝ → ℝ := fun ε => (C.c₁ / C.cΓ) *
    (C.CLoc * ε + 3 * C.cS * ε + C.C₁ * (C.CLoc * ε) ^ 2)
  have hf : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have hf0 : f 0 < 1 := by simp [f]
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp
    (hf.tendsto.eventually_lt_const hf0)
  refine ⟨min C.ε₀ (r / 2), lt_min C.epsilon_pos (by positivity), min_le_left _ _, ?_⟩
  intro ε δ hδ hδε hε h
  have he : 0 ≤ ε := hδ.trans hδε
  have he₀ : ε ≤ C.ε₀ := hε.trans (min_le_left _ _)
  have her : ε ≤ r / 2 := hε.trans (min_le_right _ _)
  have hfe : f ε < 1 := hb (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg he]
    linarith)
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hq1 : jetFlowDecay < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hp : jetFlowDecay ^ h ≤ 1 := pow_le_one₀ hq hq1.le
  have hm := jetKernelTreeScalarMajorant_bound C ε δ hδ hδε he₀ h
  have hCS : 0 ≤ C.cS := C.cS_pos.le
  have hfirst : jetFlowDecay ^ h * (3 * C.cS * δ) ≤ 3 * C.cS * ε := by
    exact (mul_le_of_le_one_left (by positivity : 0 ≤ 3 * C.cS * δ) hp).trans
      (mul_le_mul_of_nonneg_left hδε (by positivity))
  apply le_trans _ hfe.le
  apply mul_le_mul_of_nonneg_left _ (div_nonneg C.c₁_pos.le C.cΓ_pos.le)
  dsimp [f] at *
  linarith

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreeScalarMajorant_branching_smallness`

```lean
theorem jetKernelTreeScalarMajorant_branching_smallness (C : JetFlowConstants) :
    ∃ η : ℝ, 0 < η ∧ η ≤ C.ε₀ ∧ ∀ ε δ : ℝ,
      0 ≤ δ → δ ≤ ε → ε ≤ η → ∀ h : ℕ,
        (C.c₁ / C.cΓ) * (C.CLoc * ε + jetKernelTreeScalarMajorant C ε δ h) ≤ 1
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
