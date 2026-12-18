-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuarticAbsoluteSums
public import TiltedIsing.Impl.RG.JetKernelTaylorOutputSelection
import Mathlib.Tactic

/-! # Pairing the actual quartic output coefficient

The coefficient constructor is identified with its
one-coordinate sampled telescope row. Absolute convergence precedes
the input/output interchange, so repeated labels are retained.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The exact complex telescope output sum, with its full support. -/
theorem jetQuarticTelescope_tsum_complex (j : Fin 3) (z : RGAnchoredPositionTuple 3)
    (F : RGAnchoredPositionTuple 3 → ℂ) :
    (∑' x : RGAnchoredPositionTuple 3,
      if jetQuarticTelescopeSupport j x.val z then F x else 0) =
        ∑' y : ℤ × ℤ, F (jetQuarticTaylorOutput z j y) := by
  have hh := tsum_subtype {x : RGAnchoredPositionTuple 3 |
    jetQuarticTelescopeSupport j x.val z} F
  simp only [Set.indicator_apply, Set.mem_setOf_eq] at hh
  rw [← hh]
  exact ((jetQuarticTelescopeEquiv j z).symm.tsum_eq
    (fun x => F x.val)).symm

/-- Absolute convergence of the same actual sampled row on its input
index, needed to exchange its finite coordinate and telescope sums. -/
theorem jetQuarticTaylorTerm_input_pairing_summable_norm
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (A : RGAnchoredPositionTuple 3 → ℂ) (j : Fin 3) (e : Fin 2)
    (hA : Summable (fun z => ‖A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e)‖))
    (F : RGAnchoredPositionTuple 3 → ℂ) (M : ℝ) (hF : ∀ x, ‖F x‖ ≤ M) :
    Summable (fun z : RGAnchoredPositionTuple 3 =>
      ‖A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
        ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y * F (jetQuarticTaylorOutput z j y)‖) := by
  let B := fun (z x : RGAnchoredPositionTuple 3) =>
    if jetQuarticTelescopeSupport j x.val z then
      A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
        jetTaylorSampling D k 1 (z.val j.succ) (x.val j.succ) else 0
  have hs0 := jetQuarticTaylorTerm_joint_summable_norm D k hd A j e hA
  have hs : Summable (fun zx : RGAnchoredPositionTuple 3 × RGAnchoredPositionTuple 3 =>
      ‖B zx.1 zx.2 * F zx.2‖) := by
    apply (hs0.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro zx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)
  have ht := jetOrdered_norm_tsum_summable (fun x z => B z x * F x) hs.prod_symm
  have he (z : RGAnchoredPositionTuple 3) :
      (∑' x : RGAnchoredPositionTuple 3, B z x * F x) =
        A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
          ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y * F (jetQuarticTaylorOutput z j y) := by
    simp only [B, ite_mul, zero_mul]
    rw [jetQuarticTelescope_tsum_complex]
    simp only [jetQuarticTaylorOutput, jetTaylorOutput, ite_true, mul_assoc, tsum_mul_left]
  simpa only [he] using ht

/-- The output pairing of a genuine quartic coefficient is precisely
the sampled input row, with every input position and its monomial. -/
theorem jetQuarticTaylorTerm_pairing
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (A : RGAnchoredPositionTuple 3 → ℂ) (j : Fin 3) (e : Fin 2)
    (hA : Summable (fun z => ‖A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e)‖))
    (F : RGAnchoredPositionTuple 3 → ℂ) (M : ℝ) (hF : ∀ x, ‖F x‖ ≤ M) :
    (∑' x : RGAnchoredPositionTuple 3, jetQuarticTaylorTerm A D k j e x * F x) =
      ∑' z : RGAnchoredPositionTuple 3,
        A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
          ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y * F (jetQuarticTaylorOutput z j y) := by
  let B := fun (z x : RGAnchoredPositionTuple 3) =>
    if jetQuarticTelescopeSupport j x.val z then
      A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
        jetTaylorSampling D k 1 (z.val j.succ) (x.val j.succ) else 0
  have hs0 := jetQuarticTaylorTerm_joint_summable_norm D k hd A j e hA
  have hs : Summable (fun zx : RGAnchoredPositionTuple 3 × RGAnchoredPositionTuple 3 =>
      B zx.1 zx.2 * F zx.2) := by
    apply Summable.of_norm
    apply (hs0.mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro zx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hF _) (norm_nonneg _)
  calc
    _ = ∑' x : RGAnchoredPositionTuple 3, ∑' z : RGAnchoredPositionTuple 3, B z x * F x := by
      simp only [jetQuarticTaylorTerm, B, tsum_mul_right]
    _ = ∑' z : RGAnchoredPositionTuple 3, ∑' x : RGAnchoredPositionTuple 3, B z x * F x := hs.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro z
      simp only [B, ite_mul, zero_mul]
      rw [jetQuarticTelescope_tsum_complex]
      simp only [jetQuarticTaylorOutput, jetTaylorOutput, ite_true, mul_assoc, tsum_mul_left]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetQuarticTelescope_tsum_complex`

```lean
theorem jetQuarticTelescope_tsum_complex (j: Fin 3) (z: RGAnchoredPositionTuple 3)
 (F: RGAnchoredPositionTuple 3 → ℂ):
 (∑' x: RGAnchoredPositionTuple 3,
 if jetQuarticTelescopeSupport j x.val z then F x else 0) =
 ∑' y: ℤ × ℤ, F (jetQuarticTaylorOutput z j y)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuarticTaylorTerm_input_pairing_summable_norm`

```lean
theorem jetQuarticTaylorTerm_input_pairing_summable_norm
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (A: RGAnchoredPositionTuple 3 → ℂ) (j: Fin 3) (e: Fin 2)
 (hA: Summable (fun z => ‖A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e)‖))
 (F: RGAnchoredPositionTuple 3 → ℂ) (M: ℝ) (hF: ∀ x, ‖F x‖ ≤ M):
 Summable (fun z: RGAnchoredPositionTuple 3 =>
 ‖A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
 ∑' y: ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y * F (jetQuarticTaylorOutput z j y)‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuarticTaylorTerm_pairing`

```lean
theorem jetQuarticTaylorTerm_pairing
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (A: RGAnchoredPositionTuple 3 → ℂ) (j: Fin 3) (e: Fin 2)
 (hA: Summable (fun z => ‖A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e)‖))
 (F: RGAnchoredPositionTuple 3 → ℂ) (M: ℝ) (hF: ∀ x, ‖F x‖ ≤ M):
 (∑' x: RGAnchoredPositionTuple 3, jetQuarticTaylorTerm A D k j e x * F x) =
 ∑' z: RGAnchoredPositionTuple 3,
 A z * jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
 ∑' y: ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y * F (jetQuarticTaylorOutput z j y)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
