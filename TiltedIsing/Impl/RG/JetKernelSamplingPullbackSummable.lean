-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOrderedAbsoluteSums
import Mathlib.Tactic

/-! # Sampling rows with many input positions

The interpolation coordinate is one selected input leg;
the remaining relative input positions are retained in the same joint
absolute sum before fiberwise assembly of the output.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Pulling a uniformly summable sampling row back along any selected
input coordinate preserves joint absolute convergence. -/
theorem jetTaylorSampling_joint_summable_pullback {Z : Type*}
    (D : InfraredShellData) (k r : ℕ) (hd : JetSamplingKernel.Valid D k)
    (u : Z → ℤ × ℤ) (A : Z → ℂ) (hA : Summable (fun z => ‖A z‖)) :
    Summable (fun zy : Z × (ℤ × ℤ) =>
      ‖A zy.1 * jetTaylorSampling D k r (u zy.1) zy.2‖) := by
  obtain ⟨C, c, hC, hc, hb⟩ := jetTaylorSampling_output_mass_le
  have hrow (z : Z) :
      (∑' y : ℤ × ℤ, ‖jetTaylorSampling D k r (u z) y‖ₑ) ≤ ENNReal.ofReal C := by
    have hh := hb D k hd 0 (by norm_num) hc.le 1
      (jetQuadraticRelativeEquiv.symm (u z)) 1 r
    simpa only [jetPositionWeight, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
      one_mul, show (jetQuadraticRelativeEquiv.symm (u z)).val 1 = u z from rfl, mul_one] using hh
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  apply ne_top_of_le_ne_top (b := ENNReal.ofReal C * ∑' z, ‖A z‖ₑ)
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (tsum_enorm_ne_top_iff_summable_norm.mpr hA)
  · rw [ENNReal.tsum_prod']
    calc
      _ = ∑' z : Z, ‖A z‖ₑ * ∑' y : ℤ × ℤ, ‖jetTaylorSampling D k r (u z) y‖ₑ := by
        simp only [enorm_mul, ENNReal.tsum_mul_left]
      _ ≤ ∑' z : Z, ‖A z‖ₑ * ENNReal.ofReal C :=
        ENNReal.tsum_le_tsum (fun z => mul_le_mul' le_rfl (hrow z))
      _ = _ := by rw [ENNReal.tsum_mul_right]; ac_rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetTaylorSampling_joint_summable_pullback`

```lean
theorem jetTaylorSampling_joint_summable_pullback {Z: Type*}
 (D: InfraredShellData) (k r: ℕ) (hd: JetSamplingKernel.Valid D k)
 (u: Z → ℤ × ℤ) (A: Z → ℂ) (hA: Summable (fun z => ‖A z‖)):
 Summable (fun zy: Z × (ℤ × ℤ) =>
 ‖A zy.1 * jetTaylorSampling D k r (u zy.1) zy.2‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
