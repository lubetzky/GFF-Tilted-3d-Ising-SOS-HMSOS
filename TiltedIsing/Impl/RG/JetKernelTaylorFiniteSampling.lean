-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorJetAddition
public import TiltedIsing.Impl.RG.JetKernelTaylorCoefficientPairing
import Mathlib.Tactic

/-! # Finite coordinate-jet sums inside a sampled Taylor row
 The sampling row is absolutely
summable before exchanging it with the finite multi-index sum.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Every actual integrated sampling row has summable absolute mass,
uniformly in its interpolation coordinate and Taylor order. -/
theorem jetTaylorSampling_summable_norm
    (D : InfraredShellData) (k r : ℕ) (hd : JetSamplingKernel.Valid D k) (z : ℤ × ℤ) :
    Summable (fun y : ℤ × ℤ => ‖jetTaylorSampling D k r z y‖) := by
  obtain ⟨C, c, _, hc, hb⟩ := jetTaylorSampling_output_mass_le
  have hh := hb D k hd 0 (by norm_num) hc.le 1 (jetQuadraticRelativeEquiv.symm z) 1 r
  have hrow : (∑' y : ℤ × ℤ, ‖jetTaylorSampling D k r z y‖ₑ) ≤ ENNReal.ofReal C := by
    simpa only [jetPositionWeight, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
      one_mul, show (jetQuadraticRelativeEquiv.symm z).val 1 = z from rfl, mul_one] using hh
  exact tsum_enorm_ne_top_iff_summable_norm.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrow)

/-- A sampling row paired with any actual coordinate jet is absolutely
summable at every translated anchor. -/
theorem JetLowFunction.taylorSampling_jet_summable_norm
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α)
    (D : InfraredShellData) (k r : ℕ) (hd : JetSamplingKernel.Valid D k)
    (z : ℤ × ℤ) (m : JetMultiIndex) (x : ℂ) :
    Summable (fun y : ℤ × ℤ => ‖jetTaylorSampling D k r z y *
      (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))‖) := by
  let M := ∫ q, ‖(φ.jet m).density q‖ ∂(φ.jet m).spectralMeasure
  apply ((jetTaylorSampling_summable_norm D k r hd z).mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((φ.jet m).norm_value_le _) (norm_nonneg _)

/-- A finite multi-index sum can be moved inside its common sampled
row, with the literal factorial and monomial coefficients. -/
theorem JetLowFunction.taylorSampling_finite_jet_sum
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α)
    (D : InfraredShellData) (k r : ℕ) (hd : JetSamplingKernel.Valid D k)
    (z : ℤ × ℤ) (x : ℂ) :
    (∑ m : JetMultiIndex, if m.order = r then
      jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
        ∑' y : ℤ × ℤ, jetTaylorSampling D k m.order z y *
          (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0) =
      ∑' y : ℤ × ℤ, jetTaylorSampling D k r z y *
        ∑ m : JetMultiIndex, if m.order = r then
          jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
            (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0 := by
  have hs (m : JetMultiIndex) : Summable (fun y : ℤ × ℤ =>
      if m.order = r then jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
        (jetTaylorSampling D k r z y * (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) else 0) := by
    split_ifs
    · exact (φ.taylorSampling_jet_summable_norm D k r hd z m x).of_norm.mul_left _
    · exact summable_zero
  calc
    _ = ∑ m : JetMultiIndex, ∑' y : ℤ × ℤ,
        if m.order = r then jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
          (jetTaylorSampling D k r z y * (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : m.order = r
      · rw [if_pos hm]
        simp only [hm, ite_true, tsum_mul_left]
      · simp only [if_neg hm, tsum_zero]
    _ = ∑' y : ℤ × ℤ, ∑ m : JetMultiIndex,
        if m.order = r then jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
          (jetTaylorSampling D k r z y * (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))) else 0 :=
      (Summable.tsum_finsetSum (fun m _ => hs m)).symm
    _ = _ := by
      apply tsum_congr
      intro y
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      split_ifs <;> ring

/-- The first coordinate rows assemble into the actual directional
row inside the sampling sum. -/
theorem JetLowFunction.taylorSampling_finite_jet_sum_one
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (z : ℤ × ℤ) (x : ℂ) :
    (∑ m : JetMultiIndex, if m.order = 1 then
      jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
        ∑' y : ℤ × ℤ, jetTaylorSampling D k m.order z y *
          (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0) =
      ∑' y : ℤ × ℤ, jetTaylorSampling D k 1 z y *
        (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
          (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) := by
  rw [φ.taylorSampling_finite_jet_sum D k 1 hd z x]
  simp only [φ.taylor_jet_sum_one]

/-- The second coordinate rows assemble into the actual directional
quadratic-case row, retaining the mixed derivative's factor two. -/
theorem JetLowFunction.taylorSampling_finite_jet_sum_two
    {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α)
    (D : InfraredShellData) (k : ℕ) (hd : JetSamplingKernel.Valid D k)
    (z : ℤ × ℤ) (x : ℂ) :
    (∑ m : JetMultiIndex, if m.order = 2 then
      jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) *
        ∑' y : ℤ × ℤ, jetTaylorSampling D k m.order z y *
          (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0) =
      ∑' y : ℤ × ℤ, jetTaylorSampling D k 2 z y *
        ((φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).directional
          (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
            (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) := by
  rw [φ.taylorSampling_finite_jet_sum D k 2 hd z x]
  simp only [φ.taylor_jet_sum_two]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetTaylorSampling_summable_norm`

```lean
theorem jetTaylorSampling_summable_norm
 (D: InfraredShellData) (k r: ℕ) (hd: JetSamplingKernel.Valid D k) (z: ℤ × ℤ):
 Summable (fun y: ℤ × ℤ => ‖jetTaylorSampling D k r z y‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetLowFunction.taylorSampling_jet_summable_norm`

```lean
theorem JetLowFunction.taylorSampling_jet_summable_norm
 {R: ℝ} {α : Fin 4} (φ : JetLowFunction R α)
 (D: InfraredShellData) (k r: ℕ) (hd: JetSamplingKernel.Valid D k)
 (z: ℤ × ℤ) (m: JetMultiIndex) (x: ℂ):
 Summable (fun y: ℤ × ℤ => ‖jetTaylorSampling D k r z y *
 (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetLowFunction.taylorSampling_finite_jet_sum`

```lean
theorem JetLowFunction.taylorSampling_finite_jet_sum
 {R: ℝ} {α : Fin 4} (φ : JetLowFunction R α)
 (D: InfraredShellData) (k r: ℕ) (hd: JetSamplingKernel.Valid D k)
 (z: ℤ × ℤ) (x: ℂ):
 (∑ m: JetMultiIndex, if m.order = r then
 jetTaylorMonomial z m * (Nat.factorial m.order: ℂ) *
 ∑' y: ℤ × ℤ, jetTaylorSampling D k m.order z y *
 (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0) =
 ∑' y: ℤ × ℤ, jetTaylorSampling D k r z y *
 ∑ m: JetMultiIndex, if m.order = r then
 jetTaylorMonomial z m * (Nat.factorial m.order: ℂ) *
 (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetLowFunction.taylorSampling_finite_jet_sum_one`

```lean
theorem JetLowFunction.taylorSampling_finite_jet_sum_one
 {R: ℝ} {α : Fin 4} (φ : JetLowFunction R α)
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (z: ℤ × ℤ) (x: ℂ):
 (∑ m: JetMultiIndex, if m.order = 1 then
 jetTaylorMonomial z m * (Nat.factorial m.order: ℂ) *
 ∑' y: ℤ × ℤ, jetTaylorSampling D k m.order z y *
 (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0) =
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

### `JetLowFunction.taylorSampling_finite_jet_sum_two`

```lean
theorem JetLowFunction.taylorSampling_finite_jet_sum_two
 {R: ℝ} {α : Fin 4} (φ : JetLowFunction R α)
 (D: InfraredShellData) (k: ℕ) (hd: JetSamplingKernel.Valid D k)
 (z: ℤ × ℤ) (x: ℂ):
 (∑ m: JetMultiIndex, if m.order = 2 then
 jetTaylorMonomial z m * (Nat.factorial m.order: ℂ) *
 ∑' y: ℤ × ℤ, jetTaylorSampling D k m.order z y *
 (φ.jet m).value (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ)) else 0) =
 ∑' y: ℤ × ℤ, jetTaylorSampling D k 2 z y *
 ((φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).directional
 (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value
 (x + (⟨(y.1 : ℝ), (y.2 : ℝ)⟩ : ℂ))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
