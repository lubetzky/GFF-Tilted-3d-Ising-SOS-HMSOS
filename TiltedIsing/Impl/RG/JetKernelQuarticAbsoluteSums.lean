-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSamplingPullbackSummable
public import TiltedIsing.Impl.RG.JetKernelQuarticTaylorMass
import Mathlib.Tactic

/-! # Absolute output mass of quartic Taylor rows

The output support is exactly the sampled telescope
image. Its joint absolute mass follows from the actual input moment
and the uniform sampling row, before exterior projection.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Joint absolute convergence in the actual input and output tuples
of a quartic row, including its many-to-one telescope support. -/
theorem jetQuarticTaylorTerm_joint_summable_norm
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (A : RGAnchoredPositionTuple 3 → ℂ) (j : Fin 3) (e : Fin 2)
    (hA : Summable (fun z => ‖A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e)‖)) :
    Summable (fun zx : RGAnchoredPositionTuple 3 × RGAnchoredPositionTuple 3 =>
      ‖(if jetQuarticTelescopeSupport j zx.2.val zx.1 then
        A zx.1 * jetTaylorMonomial (zx.1.val j.succ) (JetMultiIndex.unit e) *
          jetTaylorSampling D k 1 (zx.1.val j.succ) (zx.2.val j.succ) else 0 : ℂ)‖) := by
  let B := fun z => A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e)
  have hs := jetTaylorSampling_joint_summable_pullback D k 1 hd (fun z => z.val j.succ) B hA
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  have hb := tsum_enorm_ne_top_iff_summable_norm.mpr hs
  apply ne_top_of_le_ne_top hb
  rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
  apply le_of_eq
  apply tsum_congr
  intro z
  change (∑' x : RGAnchoredPositionTuple 3,
    ‖(if jetQuarticTelescopeSupport j x.val z then B z *
      jetTaylorSampling D k 1 (z.val j.succ) (x.val j.succ) else 0 : ℂ)‖ₑ) = _
  simp only [apply_ite enorm, enorm_zero]
  rw [jetQuarticTelescope_tsum]
  simp only [jetQuarticTaylorOutput, jetTaylorOutput, ite_true]

/-- The actual quartic row has summable absolute output mass. -/
theorem jetQuarticTaylorTerm_summable_norm
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (A : RGAnchoredPositionTuple 3 → ℂ) (j : Fin 3) (e : Fin 2)
    (hA : Summable (fun z => ‖A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e)‖)) :
    Summable (fun x => ‖jetQuarticTaylorTerm A D k j e x‖) :=
  jetOrdered_norm_tsum_summable _ (jetQuarticTaylorTerm_joint_summable_norm D k hd A j e hA)

/-- Every actual quartic input monomial has summable absolute mass
from the first spatial moment already present in the finite kernel norm. -/
theorem JetKernel.FiniteAt.quartic_monomial_summable
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (a : Fin 4 → JetLeg) (j : Fin 4) (m : JetMultiIndex) :
    Summable (fun z : RGAnchoredPositionTuple 3 =>
      ‖K.value 4 a z.val * jetTaylorMonomial (z.val j) m‖) := by
  apply (hK.diameter_moment_summable hκ hρ hs 2 a m.order m.property).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (jetTaylorMonomial_norm_le_diameter z j m) (norm_nonneg _)

/-- The full finite derivative-label quartic coefficient has summable
relative output mass, including repeated labels and collapsed legs. -/
theorem JetKernel.FiniteAt.quarticTrimCoefficient_summable_norm
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (a : Fin 4 → JetLeg) :
    Summable (fun x : RGAnchoredPositionTuple 3 => ‖K.quarticTrimCoefficient D k a x.val‖) := by
  apply jetOrdered_norm_sum_summable
  intro j
  apply jetOrdered_norm_sum_summable
  intro e
  split_ifs
  · exact jetQuarticTaylorTerm_summable_norm D k hd _ j e
      (hK.quartic_monomial_summable hκ hρ hs (fun i => ((a i).1, JetMultiIndex.zero)) j.succ (JetMultiIndex.unit e))
  · simp only [norm_zero]
    exact summable_zero

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetQuarticTaylorTerm_joint_summable_norm`

```lean
theorem jetQuarticTaylorTerm_joint_summable_norm
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (A: RGAnchoredPositionTuple 3 → ℂ) (j: Fin 3) (e: Fin 2)
 (hA: Summable (fun z => ‖A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e)‖)):
 Summable (fun zx: RGAnchoredPositionTuple 3 × RGAnchoredPositionTuple 3 =>
 ‖(if jetQuarticTelescopeSupport j zx.2.val zx.1 then
 A zx.1 * jetTaylorMonomial (zx.1.val j.succ) (JetMultiIndex.unit e) *
 jetTaylorSampling D k 1 (zx.1.val j.succ) (zx.2.val j.succ) else 0 : ℂ)‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuarticTaylorTerm_summable_norm`

```lean
theorem jetQuarticTaylorTerm_summable_norm
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (A: RGAnchoredPositionTuple 3 → ℂ) (j: Fin 3) (e: Fin 2)
 (hA: Summable (fun z => ‖A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e)‖)):
 Summable (fun x => ‖jetQuarticTaylorTerm A D k j e x‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quartic_monomial_summable`

```lean
theorem JetKernel.FiniteAt.quartic_monomial_summable
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (a: Fin 4 → JetLeg) (j: Fin 4) (m: JetMultiIndex):
 Summable (fun z: RGAnchoredPositionTuple 3 =>
 ‖K.value 4 a z.val * jetTaylorMonomial (z.val j) m‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quarticTrimCoefficient_summable_norm`

```lean
theorem JetKernel.FiniteAt.quarticTrimCoefficient_summable_norm
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (a: Fin 4 → JetLeg):
 Summable (fun x: RGAnchoredPositionTuple 3 => ‖K.quarticTrimCoefficient D k a x.val‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
