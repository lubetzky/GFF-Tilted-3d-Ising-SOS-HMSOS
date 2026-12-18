-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorCoefficientPairing
public import TiltedIsing.Impl.RG.JetKernelOrderedRestoration
import Mathlib.Tactic

/-! # Absolute summability of ordered Taylor output coefficients
 A joint absolute row sum controls the
absolute mass of its summed output, before exterior projection.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- A joint absolute series controls the absolute series of each
summed output, even when several inputs have the same output. -/
theorem jetOrdered_norm_tsum_summable {A B : Type*} (F : A → B → ℂ)
    (hF : Summable (fun ab : A × B => ‖F ab.1 ab.2‖)) :
    Summable (fun b : B => ‖∑' a : A, F a b‖) := by
  have hs := hF.prod_symm.prod
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro b
  exact norm_tsum_le_tsum_norm (hF.prod_symm.prod_factor b)

/-- Finite assembly of absolutely summable rows is absolutely summable. -/
theorem jetOrdered_norm_sum_summable {A B : Type*} [Fintype A] (F : A → B → ℂ)
    (hF : ∀ a, Summable (fun b => ‖F a b‖)) :
    Summable (fun b => ‖∑ a, F a b‖) := by
  have hs := summable_sum (s := Finset.univ) (fun a _ => hF a)
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro b
  exact norm_sum_le _ _

/-- Every actual quadratic sampled row has an absolutely summable
output mass from its input moment, independently of its Taylor order. -/
theorem jetQuadraticTaylorTerm_summable_norm
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (A : ℤ × ℤ → ℂ) (m : JetMultiIndex)
    (hA : Summable (fun z => ‖A z * jetTaylorMonomial z m‖)) :
    Summable (fun y => ‖jetQuadraticTaylorTerm A D k m y‖) := by
  let B := fun z => A z * jetTaylorMonomial z m * (Nat.factorial m.order : ℂ)
  have hB : Summable (fun z => ‖B z‖) := by
    simpa only [B, norm_mul] using hA.mul_right ‖(Nat.factorial m.order : ℂ)‖
  have hj := jetTaylorSampling_joint_summable D k m.order hd B hB (fun _ => (1 : ℂ)) 1
    (by norm_num) (by intro y; norm_num)
  have hs : Summable (fun zy : (ℤ × ℤ) × (ℤ × ℤ) =>
      ‖B zy.1 * jetTaylorSampling D k m.order zy.1 zy.2‖) := by simpa only [mul_one] using hj
  exact jetOrdered_norm_tsum_summable (fun z y => B z * jetTaylorSampling D k m.order z y) hs

/-- Every finite derivative-label quadratic coefficient has summable
relative output mass. The input moments are supplied by its actual norm. -/
theorem JetKernel.FiniteAt.quadraticTrimCoefficient_summable_norm
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (a : Fin 2 → JetLeg) :
    Summable (fun y => ‖K.quadraticTrimCoefficient D k a y‖) := by
  apply jetOrdered_norm_sum_summable
  intro b
  apply jetOrdered_norm_sum_summable
  intro m
  split_ifs
  · exact jetQuadraticTaylorTerm_summable_norm D k hd _ m
      (hK.quadratic_monomial_summable hκ hρ hs (fun i => ((a i).1, b i)) m)
  · simp only [norm_zero]
    exact summable_zero

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetOrdered_norm_tsum_summable`

```lean
theorem jetOrdered_norm_tsum_summable {A B: Type*} (F: A → B → ℂ)
 (hF: Summable (fun ab: A × B => ‖F ab.1 ab.2‖)):
 Summable (fun b: B => ‖∑' a: A, F a b‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetOrdered_norm_sum_summable`

```lean
theorem jetOrdered_norm_sum_summable {A B: Type*} [Fintype A] (F: A → B → ℂ)
 (hF: ∀ a, Summable (fun b => ‖F a b‖)):
 Summable (fun b => ‖∑ a, F a b‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuadraticTaylorTerm_summable_norm`

```lean
theorem jetQuadraticTaylorTerm_summable_norm
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (A: ℤ × ℤ → ℂ) (m: JetMultiIndex)
 (hA: Summable (fun z => ‖A z * jetTaylorMonomial z m‖)):
 Summable (fun y => ‖jetQuadraticTaylorTerm A D k m y‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.FiniteAt.quadraticTrimCoefficient_summable_norm`

```lean
theorem JetKernel.FiniteAt.quadraticTrimCoefficient_summable_norm
 {p: Fin 2 → ℝ × ℝ} {K: JetKernel p} {κ ρ s: ℝ}
 (hK: K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (a: Fin 2 → JetLeg):
 Summable (fun y => ‖K.quadraticTrimCoefficient D k a y‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
