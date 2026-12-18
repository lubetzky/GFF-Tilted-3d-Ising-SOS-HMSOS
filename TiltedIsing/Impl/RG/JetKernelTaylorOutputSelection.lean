-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimming
public import TiltedIsing.Impl.RG.JetKernelTrimWordSupport
public import TiltedIsing.Impl.RG.JetKernelQuarticAbsoluteSums
import Mathlib.Tactic

/-! # Exact finite-word selection of Taylor output rows
 The output order is already forced by
the actual coefficient formula. The outer irrelevant-sector selector
therefore discards no Taylor remainder.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- On quartic words the relative trimming family is exactly its
constructed telescope coefficient, on every derivative word. -/
theorem JetKernel.trimRelativeCoefficients_quartic
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (a : Fin 4 → JetLeg) (z : RGAnchoredPositionTuple 3) :
    K.trimRelativeCoefficients D k 3 a z = K.quarticTrimCoefficient D k a z.val := by
  by_cases ha : jetWordOrder a = 1
  · have hi : jetIrrelevantWord a := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨he, _⟩; omega
      · intro he; omega
      · intro _; omega
    simp only [JetKernel.trimRelativeCoefficients, hi, ha, and_self, ite_true]
  · rw [K.quarticTrimCoefficient_eq_zero_of_order_ne_one D k a ha]
    simp only [JetKernel.trimRelativeCoefficients, ha, and_false, ite_false]

/-- On quadratic words the relative family is its actual second-order
coefficient, with precisely the physically null cross-flavor deletion. -/
theorem JetKernel.trimRelativeCoefficients_quadratic
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (a : Fin 2 → JetLeg) (z : RGAnchoredPositionTuple 1) :
    K.trimRelativeCoefficients D k 1 a z =
      if jetCrossQuadratic a then 0 else K.quadraticTrimCoefficient D k a (z.val 1) := by
  by_cases hc : jetCrossQuadratic a
  · have hi : ¬ jetIrrelevantWord a := fun h => h.1 hc
    simp only [JetKernel.trimRelativeCoefficients, hi, false_and, ite_false, if_pos hc]
  · rw [if_neg hc]
    by_cases ha : jetWordOrder a = 2
    · have hi : jetIrrelevantWord a := ⟨hc, fun _ => ha.ge, fun he => by omega⟩
      simp only [JetKernel.trimRelativeCoefficients, hi, ha, and_self, ite_true]
    · rw [K.quadraticTrimCoefficient_eq_zero_of_order_ne_two D k a ha]
      simp only [JetKernel.trimRelativeCoefficients, ha, and_false, ite_false]

/-- Every actual relative Taylor row is absolutely summable. Its
convergence is a consequence of the original kernel norm. -/
theorem JetKernel.FiniteAt.trimRelativeCoefficients_summable_norm
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) :
    Summable (fun z : RGAnchoredPositionTuple n => ‖K.trimRelativeCoefficients D k n a z‖) := by
  rcases n with _ | _ | _ | _ | n
  · simp only [JetKernel.trimRelativeCoefficients, norm_zero]; exact summable_zero
  · change Summable (fun z : RGAnchoredPositionTuple 1 => ‖K.trimRelativeCoefficients D k 1 a z‖)
    simp_rw [K.trimRelativeCoefficients_quadratic D k a]
    split_ifs
    · simp only [norm_zero]; exact summable_zero
    · exact (hK.quadraticTrimCoefficient_summable_norm hκ hρ hs D k hd a).comp_injective
        jetQuadraticRelativeEquiv.injective
  · simp only [JetKernel.trimRelativeCoefficients, norm_zero]; exact summable_zero
  · change Summable (fun z : RGAnchoredPositionTuple 3 => ‖K.trimRelativeCoefficients D k 3 a z‖)
    simp_rw [K.trimRelativeCoefficients_quartic D k a]
    exact hK.quarticTrimCoefficient_summable_norm hκ hρ hs D k hd a
  · simp only [JetKernel.trimRelativeCoefficients, norm_zero]; exact summable_zero

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.trimRelativeCoefficients_quartic`

```lean
theorem JetKernel.trimRelativeCoefficients_quartic
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (D: InfraredShellData) (k: ℕ)
 (a: Fin 4 → JetLeg) (z: RGAnchoredPositionTuple 3):
 K.trimRelativeCoefficients D k 3 a z = K.quarticTrimCoefficient D k a z.val
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.trimRelativeCoefficients_quadratic`

```lean
theorem JetKernel.trimRelativeCoefficients_quadratic
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (D: InfraredShellData) (k: ℕ)
 (a: Fin 2 → JetLeg) (z: RGAnchoredPositionTuple 1):
 K.trimRelativeCoefficients D k 1 a z =
 if jetCrossQuadratic a then 0 else K.quadraticTrimCoefficient D k a (z.val 1)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.trimRelativeCoefficients_summable_norm`

```lean
theorem JetKernel.FiniteAt.trimRelativeCoefficients_summable_norm
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (n: ℕ) (a: Fin (n + 1) → JetLeg):
 Summable (fun z: RGAnchoredPositionTuple n => ‖K.trimRelativeCoefficients D k n a z‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
