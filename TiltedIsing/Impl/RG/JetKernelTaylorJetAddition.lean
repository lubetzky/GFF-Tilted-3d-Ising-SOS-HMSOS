-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTaylorJetAssembly
import Mathlib.Tactic

/-! # Exact derivative-label addition in Taylor rows
 Only sums of multi-indices of total order
at most two occur. This is an exact low-function identity, including
its spectral measure and derivative density.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Add derivative labels when their total order stays in the carrier. -/
@[expose] def JetMultiIndex.add_of_order_le (m n : JetMultiIndex)
    (h : m.order + n.order ≤ 2) : JetMultiIndex :=
  ⟨m.val + n.val, by simpa only [Pi.add_apply, Finset.sum_add_distrib, JetMultiIndex.order] using h⟩

/-- The added derivative label has the sum of the two original orders. -/
theorem JetMultiIndex.add_of_order_le_order (m n : JetMultiIndex)
    (h : m.order + n.order ≤ 2) :
    (m.add_of_order_le n h).order = m.order + n.order := by
  simp only [JetMultiIndex.add_of_order_le, JetMultiIndex.order, Pi.add_apply, Finset.sum_add_distrib]

/-- A zero derivative label is literally the original low function. -/
theorem JetLowFunction.jet_zero {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α) :
    φ.jet JetMultiIndex.zero = φ := by
  simp only [JetLowFunction.jet, JetMultiIndex.zero, Pi.zero_apply, List.replicate_zero,
    List.nil_append, JetLowFunction.iteratedDirectional]

/-- A unit coordinate jet is its actual coordinate directional field. -/
theorem JetLowFunction.jet_unit {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (e : Fin 2) :
    φ.jet (JetMultiIndex.unit e) = φ.directional (if e = 0 then 1 else Complex.I) := by
  fin_cases e <;> simp [JetLowFunction.jet, JetMultiIndex.unit, JetLowFunction.iteratedDirectional]

/-- Two successive coordinate jets equal the single sum label. -/
theorem JetLowFunction.jet_jet_add_of_order_le {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (m n : JetMultiIndex) (h : m.order + n.order ≤ 2) :
    (φ.jet m).jet n = φ.jet (m.add_of_order_le n h) := by
  by_cases hm : m.order = 0
  · have hm' := (JetMultiIndex.order_eq_zero_iff m).mp hm
    subst m
    have he : JetMultiIndex.zero.add_of_order_le n h = n := by
      apply Subtype.ext
      exact zero_add _
    rw [he, φ.jet_zero]
  by_cases hn : n.order = 0
  · have hn' := (JetMultiIndex.order_eq_zero_iff n).mp hn
    subst n
    have he : m.add_of_order_le JetMultiIndex.zero h = m := by
      apply Subtype.ext
      exact add_zero _
    rw [he, JetLowFunction.jet_zero]
  have hm1 : m.order = 1 := by omega
  have hn1 : n.order = 1 := by omega
  rcases (jetMultiIndex_order_one_iff m).mp hm1 with rfl | rfl <;>
    rcases (jetMultiIndex_order_one_iff n).mp hn1 with rfl | rfl
  all_goals
    simp [JetLowFunction.jet, JetMultiIndex.add_of_order_le, JetMultiIndex.unit,
      Pi.add_apply, JetLowFunction.iteratedDirectional, JetLowFunction.directional_comm]

/-- The unique quadratic output derivative word for an input word
and a remainder multi-index. -/
@[expose] def jetQuadraticOutputWord (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex)
    (h : (b 1).order + m.order ≤ 2) : Fin 2 → JetMultiIndex :=
  ![b 0, (b 1).add_of_order_le m h]

/-- The target-word constraints in the actual coefficient formula
select exactly one output derivative word. -/
theorem jetQuadraticOutputWord_unique (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex)
    (h : (b 1).order + m.order ≤ 2) (a : Fin 2 → JetMultiIndex) :
    (a 0 = b 0 ∧ (a 1).val = (b 1).val + m.val) ↔ a = jetQuadraticOutputWord b m h := by
  constructor
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact Subtype.ext h1
  · intro he
    subst a
    exact ⟨rfl, rfl⟩

/-- Finite label assembly charges each derivative row once, including
the mixed second-order derivative. -/
theorem jetQuadraticOutputWord_sum (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex)
    (h : (b 1).order + m.order ≤ 2) (F : (Fin 2 → JetMultiIndex) → ℂ) :
    (∑ a : Fin 2 → JetMultiIndex,
      if a 0 = b 0 ∧ (a 1).val = (b 1).val + m.val then F a else 0) =
        F (jetQuadraticOutputWord b m h) := by
  simp_rw [jetQuadraticOutputWord_unique b m h]
  simp

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetMultiIndex.add_of_order_le_order`

```lean
theorem JetMultiIndex.add_of_order_le_order (m n: JetMultiIndex)
 (h: m.order + n.order ≤ 2):
 (m.add_of_order_le n h).order = m.order + n.order
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetLowFunction.jet_zero`

```lean
theorem JetLowFunction.jet_zero {R: ℝ} {α : Fin 4} (φ : JetLowFunction R α):
 φ.jet JetMultiIndex.zero = φ
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetLowFunction.jet_unit`

```lean
theorem JetLowFunction.jet_unit {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (e: Fin 2):
 φ.jet (JetMultiIndex.unit e) = φ.directional (if e = 0 then 1 else Complex.I)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetLowFunction.jet_jet_add_of_order_le`

```lean
theorem JetLowFunction.jet_jet_add_of_order_le {R: ℝ} {α : Fin 4}
 (φ : JetLowFunction R α) (m n: JetMultiIndex) (h: m.order + n.order ≤ 2):
 (φ.jet m).jet n = φ.jet (m.add_of_order_le n h)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuadraticOutputWord_unique`

```lean
theorem jetQuadraticOutputWord_unique (b: Fin 2 → JetMultiIndex) (m: JetMultiIndex)
 (h: (b 1).order + m.order ≤ 2) (a: Fin 2 → JetMultiIndex):
 (a 0 = b 0 ∧ (a 1).val = (b 1).val + m.val) ↔ a = jetQuadraticOutputWord b m h
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuadraticOutputWord_sum`

```lean
theorem jetQuadraticOutputWord_sum (b: Fin 2 → JetMultiIndex) (m: JetMultiIndex)
 (h: (b 1).order + m.order ≤ 2) (F: (Fin 2 → JetMultiIndex) → ℂ):
 (∑ a: Fin 2 → JetMultiIndex,
 if a 0 = b 0 ∧ (a 1).val = (b 1).val + m.val then F a else 0) =
 F (jetQuadraticOutputWord b m h)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
