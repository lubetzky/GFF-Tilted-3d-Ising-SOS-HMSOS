-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuarticCoefficientPairing
public import TiltedIsing.Impl.RG.JetKernelTaylorFiniteSampling
public import TiltedIsing.Impl.RG.JetKernelQuarticOrderedSubtraction
import Mathlib.Tactic

/-! # Directional assembly of all six actual quartic Taylor rows

Coordinate derivatives are assembled inside the
sampling row and then along the three-leg telescope, with every
collapsed and retained field occurrence in its original order.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The two unit derivative rows are the sampled directional row. -/
theorem JetLowFunction.taylorSampling_unit_sum
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (z : ℤ × ℤ) (x : ℂ) :
    (∑ e : Fin 2, jetTaylorMonomial z (JetMultiIndex.unit e) *
      ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 z y *
        ((φ.jet (JetMultiIndex.unit e)).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)))) =
      ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 z y *
        (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
          (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) := by
  have he := φ.taylorSampling_finite_jet_sum_one D k hd z x
  have hne : JetMultiIndex.unit 0 ≠ JetMultiIndex.unit 1 := by
    intro h
    have hh := congrArg (fun m : JetMultiIndex => m.val 0) h
    norm_num [JetMultiIndex.unit] at hh
  have hf : Finset.univ.filter (fun m : JetMultiIndex => m.order = 1) =
      {JetMultiIndex.unit 0, JetMultiIndex.unit 1} := by
    ext m
    simp [jetMultiIndex_order_one_iff]
  rw [← Finset.sum_filter, hf, Finset.sum_pair hne] at he
  simpa [JetMultiIndex.order, JetMultiIndex.unit, Fin.sum_univ_two] using he

/-- The three actual products of already collapsed and not-yet-collapsed
quartic fields, excluding the differentiated occurrence. -/
@[expose] noncomputable def jetQuarticCollapsedProduct {R : ℝ} {α : Fin 4 → Fin 4}
    (φ : (i : Fin 4) → JetLowFunction R (α i)) (b : ℂ)
    (z : RGAnchoredPositionTuple 3) (j : Fin 3) : ℂ :=
  ![(φ 0).value b * (φ 2).value (b + (⟨((z.val 2).1 : ℝ), ((z.val 2).2 : ℝ)⟩ : ℂ)) *
      (φ 3).value (b + (⟨((z.val 3).1 : ℝ), ((z.val 3).2 : ℝ)⟩ : ℂ)),
    (φ 0).value b * (φ 1).value b *
      (φ 3).value (b + (⟨((z.val 3).1 : ℝ), ((z.val 3).2 : ℝ)⟩ : ℂ)),
    (φ 0).value b * (φ 1).value b * (φ 2).value b] j

/-- The selected output derivative word carries the differentiated
field at its sampled position, with every other field exactly in quartic-case order. -/
theorem jetTranslatedJetProduct_quartic_output
    {R : ℝ} {α : Fin 4 → Fin 4}
    (φ : (i : Fin 4) → JetLowFunction R (α i)) (b : ℂ)
    (z : RGAnchoredPositionTuple 3) (j : Fin 3) (e : Fin 2) (y : ℤ × ℤ) :
    jetTranslatedJetProduct φ (jetQuarticTaylorWord j e) b (jetQuarticTaylorOutput z j y).val =
      jetQuarticCollapsedProduct φ b z j *
        ((φ j.succ).jet (JetMultiIndex.unit e)).value (b + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) := by
  have hz : b + (⟨0, 0⟩ : ℂ) = b := by
    change b + 0 = b
    exact add_zero b
  fin_cases j <;>
    simp [jetTranslatedJetProduct, jetQuarticTaylorWord, jetQuarticTaylorOutput, jetTaylorOutput,
      jetQuarticCollapsedProduct, JetLowFunction.jet_zero, Fin.prod_univ_succ, hz]
  all_goals ring

/-- At a fixed input tuple, the six actual coordinate rows assemble
into the literal three-leg sampled telescope. -/
theorem jetQuartic_coordinate_rows_eq_sampled_remainder
    {R : ℝ} {α : Fin 4 → Fin 4}
    (φ : (i : Fin 4) → JetLowFunction R (α i)) (D : InfraredShellData) (k : ℕ)
    (hd : JetSamplingKernel.Valid D k) (b : ℂ) (z : RGAnchoredPositionTuple 3) :
    (∑ j : Fin 3, ∑ e : Fin 2,
      jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
        ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y *
          jetTranslatedJetProduct φ (jetQuarticTaylorWord j e) b (jetQuarticTaylorOutput z j y).val) =
      jetQuarticSampledRemainder φ D k b z := by
  have hcol (j : Fin 3) :
      (∑ e : Fin 2, jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
        ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y *
          jetTranslatedJetProduct φ (jetQuarticTaylorWord j e) b (jetQuarticTaylorOutput z j y).val) =
      jetQuarticCollapsedProduct φ b z j *
        ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y *
          ((φ j.succ).directional (⟨((z.val j.succ).1 : ℝ), ((z.val j.succ).2 : ℝ)⟩ : ℂ)).value
            (b + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) := by
    rw [← (φ j.succ).taylorSampling_unit_sum D k hd (z.val j.succ) b, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [jetTranslatedJetProduct_quartic_output]
    have he : (∑' y : ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y *
        (jetQuarticCollapsedProduct φ b z j *
          ((φ j.succ).jet (JetMultiIndex.unit e)).value (b + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)))) =
      jetQuarticCollapsedProduct φ b z j * ∑' y : ℤ × ℤ,
        jetTaylorSampling D k 1 (z.val j.succ) y *
          ((φ j.succ).jet (JetMultiIndex.unit e)).value (b + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro y
      ring
    rw [he]
    ring
  simp_rw [hcol]
  simp [Fin.sum_univ_succ, Fin.sum_univ_two, jetQuarticCollapsedProduct, jetQuarticSampledRemainder]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetLowFunction.taylorSampling_unit_sum`

```lean
theorem JetLowFunction.taylorSampling_unit_sum
 {R: ℝ} {α : Fin 4} (φ : JetLowFunction R α)
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (z: ℤ × ℤ) (x: ℂ):
 (∑ e: Fin 2, jetTaylorMonomial z (JetMultiIndex.unit e) *
 ∑' y: ℤ × ℤ, jetTaylorSampling D k 1 z y *
 ((φ.jet (JetMultiIndex.unit e)).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)))) =
 ∑' y: ℤ × ℤ, jetTaylorSampling D k 1 z y *
 (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
 (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetTranslatedJetProduct_quartic_output`

```lean
theorem jetTranslatedJetProduct_quartic_output
 {R: ℝ} {α : Fin 4 → Fin 4}
 (φ : (i: Fin 4) → JetLowFunction R (α i)) (b: ℂ)
 (z: RGAnchoredPositionTuple 3) (j: Fin 3) (e: Fin 2) (y: ℤ × ℤ):
 jetTranslatedJetProduct φ (jetQuarticTaylorWord j e) b (jetQuarticTaylorOutput z j y).val =
 jetQuarticCollapsedProduct φ b z j *
 ((φ j.succ).jet (JetMultiIndex.unit e)).value (b + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuartic_coordinate_rows_eq_sampled_remainder`

```lean
theorem jetQuartic_coordinate_rows_eq_sampled_remainder
 {R: ℝ} {α : Fin 4 → Fin 4}
 (φ : (i: Fin 4) → JetLowFunction R (α i)) (D: InfraredShellData) (k: ℕ)
 (hd: JetSamplingKernel.Valid D k) (b: ℂ) (z: RGAnchoredPositionTuple 3):
 (∑ j: Fin 3, ∑ e: Fin 2,
 jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
 ∑' y: ℤ × ℤ, jetTaylorSampling D k 1 (z.val j.succ) y *
 jetTranslatedJetProduct φ (jetQuarticTaylorWord j e) b (jetQuarticTaylorOutput z j y).val) =
 jetQuarticSampledRemainder φ D k b z
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
