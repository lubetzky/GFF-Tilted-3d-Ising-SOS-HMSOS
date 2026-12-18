-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorJetAddition
public import TiltedIsing.Impl.RG.JetKernelOrderedAbsoluteSums
import Mathlib.Tactic

/-! # Finite derivative-word assembly of the actual quadratic coefficient
 The constructed coefficient is summed over
every output derivative word. Its selectors identify exactly one output
for each input word and Taylor multi-index, with no multiplicity loss.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Every admitted quadratic remainder fits inside the two-jet carrier. -/
theorem jetQuadraticTaylor_add_order_le (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex)
    (hb : (∑ i, (b i).order) < 2) (hm : m.order = 2 - ∑ i, (b i).order) :
    (b 1).order + m.order ≤ 2 := by
  simp only [Fin.sum_univ_two] at hb hm
  omega

/-- Exact finite assembly of every output derivative word of the two sampling
Taylor remainders. The test coefficient `F` is arbitrary; the infinite input
sum remains inside the literal constructed Taylor row. -/
theorem JetKernel.quadraticTrimCoefficient_finite_jet_sum
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (D : InfraredShellData) (k : ℕ)
    (α : Fin 2 → Fin 4) (y : ℤ × ℤ) (F : (Fin 2 → JetMultiIndex) → ℂ) :
    (∑ a : Fin 2 → JetMultiIndex,
      K.quadraticTrimCoefficient D k (fun i => (α i, a i)) y * F a) =
    ∑ b : Fin 2 → JetMultiIndex, if hb : (∑ i, (b i).order) < 2 then
      ∑ m : JetMultiIndex, if hm : m.order = 2 - ∑ i, (b i).order then
        jetQuadraticTaylorTerm (fun z => K.value 2 (fun i => (α i, b i)) ![0, z]) D k m y *
          F (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) else 0 else 0 := by
  simp only [JetKernel.quadraticTrimCoefficient, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : (∑ i, (b i).order) < 2
  · rw [dif_pos hb]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m.order = 2 - ∑ i, (b i).order
    · rw [dif_pos hm]
      have hcond (a : Fin 2 → JetMultiIndex) :
          ((∑ i, (b i).order) < 2 ∧ m.order = 2 - ∑ i, (b i).order ∧
            a 0 = b 0 ∧ (a 1).val = (b 1).val + m.val) ↔
              (a 0 = b 0 ∧ (a 1).val = (b 1).val + m.val) := by
        simp only [hb, hm, true_and]
      simp_rw [hcond]
      simp_rw [ite_mul, zero_mul, jetQuadraticOutputWord_unique b m
        (jetQuadraticTaylor_add_order_le b m hb hm)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    · simp only [hb, hm, true_and, false_and, and_false, ite_false, dite_false, zero_mul, Finset.sum_const_zero]
  · simp only [hb, false_and, and_false, ite_false, dite_false, zero_mul, Finset.sum_const_zero]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetQuadraticTaylor_add_order_le`

```lean
theorem jetQuadraticTaylor_add_order_le (b: Fin 2 → JetMultiIndex) (m: JetMultiIndex)
 (hb: (∑ i, (b i).order) < 2) (hm: m.order = 2 - ∑ i, (b i).order):
 (b 1).order + m.order ≤ 2
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quadraticTrimCoefficient_finite_jet_sum`

```lean
theorem JetKernel.quadraticTrimCoefficient_finite_jet_sum
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (D: InfraredShellData) (k: ℕ)
 (α : Fin 2 → Fin 4) (y: ℤ × ℤ) (F: (Fin 2 → JetMultiIndex) → ℂ):
 (∑ a: Fin 2 → JetMultiIndex,
 K.quadraticTrimCoefficient D k (fun i => (α i, a i)) y * F a) =
 ∑ b: Fin 2 → JetMultiIndex, if hb: (∑ i, (b i).order) < 2 then
 ∑ m: JetMultiIndex, if hm: m.order = 2 - ∑ i, (b i).order then
 jetQuadraticTaylorTerm (fun z => K.value 2 (fun i => (α i, b i)) ![0, z]) D k m y *
 F (jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm)) else 0 else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
