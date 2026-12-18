-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelQuarticPinnedSubtraction
public import TiltedIsing.Impl.RG.JetKernelQuarticDiagonal
import Mathlib.Tactic

/-! # The actual input and diagonal rows of quartic subtraction

The removed quartic input has precisely its
zero derivative word. The collapsed output has that word and one
relative position. Both selectors are assembled exactly, before norms.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A derivative word has zero total order exactly when all its labels
are the zero derivative. -/
theorem jetDerivativeWord_order_eq_zero_iff {n : ℕ} (m : Fin n → JetMultiIndex) :
    (∑ i, (m i).order) = 0 ↔ m = fun _ => JetMultiIndex.zero := by
  constructor
  · intro hm
    funext i
    apply (JetMultiIndex.order_eq_zero_iff _).mp
    have hh := Finset.single_le_sum (fun j _ => Nat.zero_le (m j).order) (Finset.mem_univ i)
    omega
  · rintro rfl
    simp [JetMultiIndex.order, JetMultiIndex.zero]

/-- In degree four the complementary source rows have exactly their
zero derivative word, on every flavor word. -/
theorem JetKernel.removedSectors_quartic_value
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (α : Fin 4 → Fin 4) (m : Fin 4 → JetMultiIndex) (x : Fin 4 → ℤ × ℤ) :
    K.removedSectors.value 4 (fun i => (α i, m i)) x =
      if m = (fun _ => JetMultiIndex.zero) then
        K.value 4 (fun i => (α i, JetMultiIndex.zero)) x else 0 := by
  rw [K.removedSectors_value]
  by_cases hm : m = (fun _ => JetMultiIndex.zero)
  · subst m
    have hi : ¬ jetIrrelevantWord (fun i => (α i, JetMultiIndex.zero)) := by
      intro h
      have hh := h.2.2 rfl
      simp [jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero] at hh
    simp only [if_neg hi, if_pos rfl, ite_true]
  · have ho : 1 ≤ ∑ i, (m i).order := by
      have hz := (jetDerivativeWord_order_eq_zero_iff m).not.mpr hm
      omega
    have hi : jetIrrelevantWord (fun i => (α i, m i)) := by
      refine ⟨?_, ?_, ?_⟩
      · rintro ⟨h, _⟩; omega
      · intro h; omega
      · intro _; exact ho
    simp only [if_pos hi, if_neg hm]

/-- The complete finite derivative-word pairing of the removed quartic
is the original zero-jet input row, without a flavor restriction. -/
theorem JetKernel.removedSectors_quartic_pairing
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (α : Fin 4 → Fin 4)
    (F : (Fin 4 → JetMultiIndex) → RGAnchoredPositionTuple 3 → ℂ) :
    (∑ m : Fin 4 → JetMultiIndex, ∑' z : RGAnchoredPositionTuple 3,
      K.removedSectors.value 4 (fun i => (α i, m i)) z.val * F m z) =
      ∑' z : RGAnchoredPositionTuple 3,
        K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val * F (fun _ => JetMultiIndex.zero) z := by
  rw [Finset.sum_eq_single (fun _ : Fin 4 => JetMultiIndex.zero)]
  · simp only [K.removedSectors_quartic_value, if_pos rfl, ite_true]
  · intro m _ hm
    simp only [K.removedSectors_quartic_value, if_neg hm, zero_mul, tsum_zero]
  · simp

/-- The zero relative quartet, with its anchor explicitly zero. -/
@[expose] def jetQuarticZeroRelative : RGAnchoredPositionTuple 3 := ⟨0, rfl⟩

/-- All zero relative positions mean precisely the zero relative tuple. -/
theorem jetQuarticZeroRelative_iff (z : RGAnchoredPositionTuple 3) :
    (∀ i, z.val i = 0) ↔ z = jetQuarticZeroRelative := by
  constructor
  · intro hz
    apply Subtype.ext
    exact funext hz
  · rintro rfl
    exact fun _ => rfl

/-- The complete derivative and position pairing of the raw quartic
diagonal is its actual zero-momentum coefficient times the diagonal test. -/
theorem JetKernel.quarticDiagonalRelative_pairing
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (α : Fin 4 → Fin 4)
    (F : (Fin 4 → JetMultiIndex) → RGAnchoredPositionTuple 3 → ℂ) :
    (∑ m : Fin 4 → JetMultiIndex, ∑' z : RGAnchoredPositionTuple 3,
      K.quarticDiagonalRelative 3 (fun i => (α i, m i)) z * F m z) =
      K.symbol 3 α 0 * F (fun _ => JetMultiIndex.zero) jetQuarticZeroRelative := by
  have hm (m : Fin 4 → JetMultiIndex) :
      (∀ i, m i = JetMultiIndex.zero) ↔ m = fun _ => JetMultiIndex.zero := funext_iff.symm
  simp only [JetKernel.quarticDiagonalRelative, hm, jetQuarticZeroRelative_iff, and_iff_left_iff_imp]
  rw [Finset.sum_eq_single (fun _ : Fin 4 => JetMultiIndex.zero)]
  · simp
  · intro m _ hn
    simp [hn]
  · simp

/-- Every raw diagonal row has finite absolute mass; it is supported
at its single zero relative position, before exterior projection. -/
theorem JetKernel.quarticDiagonalRelative_summable_norm
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (a : Fin 4 → JetLeg) :
    Summable (fun z : RGAnchoredPositionTuple 3 => ‖K.quarticDiagonalRelative 3 a z‖) := by
  by_cases ha : ∀ i, (a i).2 = JetMultiIndex.zero
  · simp only [JetKernel.quarticDiagonalRelative, ha, true_and, jetQuarticZeroRelative_iff]
    simp only [apply_ite norm, norm_zero, forall_const, true_and]
    exact (hasSum_ite_eq jetQuarticZeroRelative ‖K.symbol 3 (fun i => (a i).1) 0‖).summable
  · simp only [JetKernel.quarticDiagonalRelative, ha, false_and, ite_false, norm_zero]
    exact summable_zero

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetDerivativeWord_order_eq_zero_iff`

```lean
theorem jetDerivativeWord_order_eq_zero_iff {n: ℕ} (m: Fin n → JetMultiIndex):
 (∑ i, (m i).order) = 0 ↔ m = fun _ => JetMultiIndex.zero
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.removedSectors_quartic_value`

```lean
theorem JetKernel.removedSectors_quartic_value
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p)
 (α : Fin 4 → Fin 4) (m: Fin 4 → JetMultiIndex) (x: Fin 4 → ℤ × ℤ):
 K.removedSectors.value 4 (fun i => (α i, m i)) x =
 if m = (fun _ => JetMultiIndex.zero) then
 K.value 4 (fun i => (α i, JetMultiIndex.zero)) x else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.removedSectors_quartic_pairing`

```lean
theorem JetKernel.removedSectors_quartic_pairing
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (α : Fin 4 → Fin 4)
 (F: (Fin 4 → JetMultiIndex) → RGAnchoredPositionTuple 3 → ℂ):
 (∑ m: Fin 4 → JetMultiIndex, ∑' z: RGAnchoredPositionTuple 3,
 K.removedSectors.value 4 (fun i => (α i, m i)) z.val * F m z) =
 ∑' z: RGAnchoredPositionTuple 3,
 K.value 4 (fun i => (α i, JetMultiIndex.zero)) z.val * F (fun _ => JetMultiIndex.zero) z
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetQuarticZeroRelative_iff`

```lean
theorem jetQuarticZeroRelative_iff (z: RGAnchoredPositionTuple 3):
 (∀ i, z.val i = 0) ↔ z = jetQuarticZeroRelative
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quarticDiagonalRelative_pairing`

```lean
theorem JetKernel.quarticDiagonalRelative_pairing
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (α : Fin 4 → Fin 4)
 (F: (Fin 4 → JetMultiIndex) → RGAnchoredPositionTuple 3 → ℂ):
 (∑ m: Fin 4 → JetMultiIndex, ∑' z: RGAnchoredPositionTuple 3,
 K.quarticDiagonalRelative 3 (fun i => (α i, m i)) z * F m z) =
 K.symbol 3 α 0 * F (fun _ => JetMultiIndex.zero) jetQuarticZeroRelative
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quarticDiagonalRelative_summable_norm`

```lean
theorem JetKernel.quarticDiagonalRelative_summable_norm
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (a: Fin 4 → JetLeg):
 Summable (fun z: RGAnchoredPositionTuple 3 => ‖K.quarticDiagonalRelative 3 a z‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
