-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuadraticSubtraction
import Mathlib.Tactic

/-! # Finite derivative-label assembly for quadratic subtraction

§5.4.1 [`sec:infrared-scales`]. The finite sum is over the
actual derivative labels of the kernel carrier, with the Taylor
multi-factorials retained. These identities identify those labels with
the directional rows used in the sampled subtraction formulas.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The degree-two derivative label specified by its two exponents. -/
@[expose] def jetTaylorSecondIndex (i : Fin 3) : JetMultiIndex :=
  ⟨![2 - i.val, i.val], by simp; omega⟩

/-- Exactly the two coordinate labels occur at first order. -/
theorem jetMultiIndex_order_one_iff (m : JetMultiIndex) :
    m.order = 1 ↔ m = JetMultiIndex.unit 0 ∨ m = JetMultiIndex.unit 1 := by
  constructor
  · intro h
    have hsum : m.val 0 + m.val 1 = 1 := by
      simpa [JetMultiIndex.order, Fin.sum_univ_two] using h
    have hm : m.val 0 = 0 ∨ m.val 0 = 1 := by omega
    rcases hm with hm | hm
    · right
      apply Subtype.ext
      funext e
      fin_cases e <;> simp [JetMultiIndex.unit] <;> omega
    · left
      apply Subtype.ext
      funext e
      fin_cases e <;> simp [JetMultiIndex.unit] <;> omega
  · rintro (rfl | rfl) <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit]

/-- Exactly the three symmetric coordinate labels occur at second order. -/
theorem jetMultiIndex_order_two_iff (m : JetMultiIndex) :
    m.order = 2 ↔ m = jetTaylorSecondIndex 0 ∨
      m = jetTaylorSecondIndex 1 ∨ m = jetTaylorSecondIndex 2 := by
  constructor
  · intro h
    have hsum : m.val 0 + m.val 1 = 2 := by
      simpa [JetMultiIndex.order, Fin.sum_univ_two] using h
    have hm : m.val 1 = 0 ∨ m.val 1 = 1 ∨ m.val 1 = 2 := by omega
    rcases hm with hm | hm | hm
    · left
      apply Subtype.ext
      funext e
      fin_cases e <;> simp [jetTaylorSecondIndex] <;> omega
    · right; left
      apply Subtype.ext
      funext e
      fin_cases e <;> simp [jetTaylorSecondIndex] <;> omega
    · right; right
      apply Subtype.ext
      funext e
      fin_cases e <;> simp [jetTaylorSecondIndex] <;> omega
  · rintro (rfl | rfl | rfl) <;>
      norm_num [JetMultiIndex.order, jetTaylorSecondIndex]

/-- The first-order finite derivative sum equals the directional row. -/
theorem JetLowFunction.taylor_jet_sum_one {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (z : ℤ × ℤ) (x : ℂ) :
    (∑ m : JetMultiIndex, if m.order = 1 then
      jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) * (φ.jet m).value x
      else 0) =
    (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x := by
  let S : Finset JetMultiIndex := {JetMultiIndex.unit 0, JetMultiIndex.unit 1}
  have hsum : (∑ m : JetMultiIndex, if m.order = 1 then
      jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) * (φ.jet m).value x
      else 0) = ∑ m ∈ S,
        jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) * (φ.jet m).value x := by
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp [S, jetMultiIndex_order_one_iff]
  rw [hsum, φ.directional_coordinate_value]
  have hne : JetMultiIndex.unit 0 ≠ JetMultiIndex.unit 1 := by
    intro h
    have := congrArg (fun m : JetMultiIndex => m.val 0) h
    norm_num [JetMultiIndex.unit] at this
  change (∑ m ∈ {JetMultiIndex.unit 0, JetMultiIndex.unit 1},
    jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) * (φ.jet m).value x) = _
  rw [Finset.sum_pair hne]
  simp [jetTaylorMonomial, JetMultiIndex.order, JetMultiIndex.unit,
    JetLowFunction.jet, JetLowFunction.iteratedDirectional,
    jetMomentumCoordinate, rgIntegerDisplacement]

/-- The second-order finite derivative sum includes the mixed row twice,
exactly as the second directional derivative requires. -/
theorem JetLowFunction.taylor_jet_sum_two {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (z : ℤ × ℤ) (x : ℂ) :
    (∑ m : JetMultiIndex, if m.order = 2 then
      jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) * (φ.jet m).value x
      else 0) =
    ((φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).directional
      (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x := by
  let S : Finset JetMultiIndex :=
    {jetTaylorSecondIndex 0, jetTaylorSecondIndex 1, jetTaylorSecondIndex 2}
  have hsum : (∑ m : JetMultiIndex, if m.order = 2 then
      jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) * (φ.jet m).value x
      else 0) = ∑ m ∈ S,
        jetTaylorMonomial z m * (Nat.factorial m.order : ℂ) * (φ.jet m).value x := by
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp [S, jetMultiIndex_order_two_iff]
  rw [hsum, φ.directional_twice_coordinate_value]
  have hne (i j : Fin 3) (h : i ≠ j) : jetTaylorSecondIndex i ≠ jetTaylorSecondIndex j := by
    intro he
    apply h
    apply Fin.ext
    exact congrArg (fun m : JetMultiIndex => m.val 1) he
  simp [S, hne, jetTaylorMonomial, JetMultiIndex.order, jetTaylorSecondIndex,
    JetLowFunction.jet, JetLowFunction.iteratedDirectional,
    jetMomentumCoordinate, rgIntegerDisplacement]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetMultiIndex_order_one_iff`

```lean
theorem jetMultiIndex_order_one_iff (m: JetMultiIndex):
 m.order = 1 ↔ m = JetMultiIndex.unit 0 ∨ m = JetMultiIndex.unit 1
```

Quantifiers and hypotheses: all displayed binders, in their displayed order.
Kernel finiteness and positivity, where displayed, supply actual coefficient
convergence. Low functions, where displayed, have their genuine spectral
carrier; summable-field hypotheses justify the lattice sums. The reciprocal
condition, where displayed, is exactly the symbol carrier condition.
Conclusion: the complete proposition after the final binder colon.
Source role: the preceding docstring; an internal assembly ingredient of
§5.4.1 [`sec:infrared-scales`], not a source node.

### `jetMultiIndex_order_two_iff`

```lean
theorem jetMultiIndex_order_two_iff (m: JetMultiIndex):
 m.order = 2 ↔ m = jetTaylorSecondIndex 0 ∨
 m = jetTaylorSecondIndex 1 ∨ m = jetTaylorSecondIndex 2
```

Quantifiers and hypotheses: all displayed binders, in their displayed order.
Kernel finiteness and positivity, where displayed, supply actual coefficient
convergence. Low functions, where displayed, have their genuine spectral
carrier; summable-field hypotheses justify the lattice sums. The reciprocal
condition, where displayed, is exactly the symbol carrier condition.
Conclusion: the complete proposition after the final binder colon.
Source role: the preceding docstring; an internal assembly ingredient of
§5.4.1 [`sec:infrared-scales`], not a source node.

### `JetLowFunction.taylor_jet_sum_one`

```lean
theorem JetLowFunction.taylor_jet_sum_one {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (z: ℤ × ℤ) (x: ℂ):
 (∑ m: JetMultiIndex, if m.order = 1 then
 jetTaylorMonomial z m * (Nat.factorial m.order: ℂ) * (φ.jet m).value x
 else 0) =
 (φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x
```

Quantifiers and hypotheses: all displayed binders, in their displayed order.
Kernel finiteness and positivity, where displayed, supply actual coefficient
convergence. Low functions, where displayed, have their genuine spectral
carrier; summable-field hypotheses justify the lattice sums. The reciprocal
condition, where displayed, is exactly the symbol carrier condition.
Conclusion: the complete proposition after the final binder colon.
Source role: the preceding docstring; an internal assembly ingredient of
§5.4.1 [`sec:infrared-scales`], not a source node.

### `JetLowFunction.taylor_jet_sum_two`

```lean
theorem JetLowFunction.taylor_jet_sum_two {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (z: ℤ × ℤ) (x: ℂ):
 (∑ m: JetMultiIndex, if m.order = 2 then
 jetTaylorMonomial z m * (Nat.factorial m.order: ℂ) * (φ.jet m).value x
 else 0) =
 ((φ.directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).directional
 (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value x
```

Quantifiers and hypotheses: all displayed binders, in their displayed order.
Kernel finiteness and positivity, where displayed, supply actual coefficient
convergence. Low functions, where displayed, have their genuine spectral
carrier; summable-field hypotheses justify the lattice sums. The reciprocal
condition, where displayed, is exactly the symbol carrier condition.
Conclusion: the complete proposition after the final binder colon.
-/
