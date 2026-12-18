-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimAdd
import Mathlib.Tactic

/-! # Scalar homogeneity of the sampled trimming map

All identities retain the actual
sampling sums, the Fermi character and the exterior projection.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The quadratic sampled coefficient is homogeneous without a convergence premise. -/
theorem JetKernel.quadraticTrimCoefficient_smul {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (c : ℂ) (D : InfraredShellData) (k : ℕ)
    (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
    (K.smul c).quadraticTrimCoefficient D k a y = c * K.quadraticTrimCoefficient D k a y := by
  unfold quadraticTrimCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs
  · simp only [JetKernel.smul, mul_assoc, tsum_mul_left]
  · simp

/-- The quartic sampled telescope retains scalar homogeneity. -/
theorem JetKernel.quarticTrimCoefficient_smul {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (c : ℂ) (D : InfraredShellData) (k : ℕ)
    (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
    (K.smul c).quarticTrimCoefficient D k a x = c * K.quarticTrimCoefficient D k a x := by
  unfold quarticTrimCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs
  · have he (z : RGAnchoredPositionTuple 3) :
        (if jetQuarticTelescopeSupport j x z then
          (K.smul c).value 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val *
            jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
            jetTaylorSampling D k 1 (z.val j.succ) (x j.succ) else 0) =
        c * (if jetQuarticTelescopeSupport j x z then
          K.value 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val *
            jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
            jetTaylorSampling D k 1 (z.val j.succ) (x j.succ) else 0) := by
      split_ifs <;> simp only [JetKernel.smul, mul_assoc, mul_zero]
    simp_rw [he]
    exact tsum_mul_left
  · simp

/-- Restoration and exterior projection preserve scalar homogeneity. -/
theorem JetKernel.ofRelative_smul (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (c : ℂ) :
    JetKernel.ofRelative p (fun n a x => c * f n a x) = (JetKernel.ofRelative p f).smul c := by
  apply JetKernel.ext_value
  funext n a x
  have he (b : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) :
      jetRestoreRelative p (fun n a x => c * f n a x) n b y =
        c * jetRestoreRelative p f n b y := by
    cases n with
    | zero => simp [jetRestoreRelative]
    | succ n => simp only [jetRestoreRelative]; split_ifs <;> ring
  change jetAntisymmetrize _ n a x = c * jetAntisymmetrize _ n a x
  simp only [jetAntisymmetrize, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  ring

/-- The entire trimming operator is exactly homogeneous on full kernels. -/
theorem JetKernel.trim_smul {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (c : ℂ) (D : InfraredShellData) (k : ℕ) :
    (K.smul c).trim D k = (K.trim D k).smul c := by
  have he : (K.smul c).trimRelativeCoefficients D k =
      fun n a x => c * K.trimRelativeCoefficients D k n a x := by
    funext n a x
    rcases n with _ | _ | _ | _ | n <;> simp only [trimRelativeCoefficients]
    all_goals try simp only [mul_zero]
    all_goals split_ifs
    · exact quadraticTrimCoefficient_smul K c D k a _
    · simp
    · exact quarticTrimCoefficient_smul K c D k a _
    · simp
  unfold JetKernel.trim
  rw [he, JetKernel.ofRelative_smul]
  apply JetKernel.ext_value
  funext n a x
  change (if jetIrrelevantWord a then c * K.value n a x else 0) + c * _ =
    c * ((if jetIrrelevantWord a then K.value n a x else 0) + _)
  split_ifs <;> ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `JetKernel.quadraticTrimCoefficient_smul`

```lean
theorem JetKernel.quadraticTrimCoefficient_smul {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (c: ℂ) (D: InfraredShellData) (k: ℕ)
 (a: Fin 2 → JetLeg) (y: ℤ × ℤ):
 (K.smul c).quadraticTrimCoefficient D k a y = c * K.quadraticTrimCoefficient D k a y
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernel.quarticTrimCoefficient_smul`

```lean
theorem JetKernel.quarticTrimCoefficient_smul {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (c: ℂ) (D: InfraredShellData) (k: ℕ)
 (a: Fin 4 → JetLeg) (x: Fin 4 → ℤ × ℤ):
 (K.smul c).quarticTrimCoefficient D k a x = c * K.quarticTrimCoefficient D k a x
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernel.ofRelative_smul`

```lean
theorem JetKernel.ofRelative_smul (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 (c: ℂ):
 JetKernel.ofRelative p (fun n a x => c * f n a x) = (JetKernel.ofRelative p f).smul c
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernel.trim_smul`

```lean
theorem JetKernel.trim_smul {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (c: ℂ) (D: InfraredShellData) (k: ℕ):
 (K.smul c).trim D k = (K.trim D k).smul c
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
