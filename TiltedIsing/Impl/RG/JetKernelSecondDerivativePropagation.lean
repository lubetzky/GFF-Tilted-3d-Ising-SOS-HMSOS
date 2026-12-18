-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-! # The two-mark geometric convolution

Theorem 5.17 [`thm:conditional-renormalized-trees`]. These are propagation
lemmas for the inhomogeneous second-variation recurrence. The forcing
must include mixed normalization derivatives of the scale-changing carry.
They are internal helpers.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Two first-variation decays and the remaining carry leave a geometric
reserve measured from the later of the two marked scales. -/
theorem jetTwoMark_decay_factorization (q : ℝ) (j i k l : ℕ)
    (hi : max k l ≤ i) (hij : i ≤ j) :
    q ^ (j - i) * q ^ (i - k) * q ^ (i - l) =
      q ^ (j - min k l) * q ^ (i - max k l) := by
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  omega

/-- The exact finite convolution, with no
factor depending on the terminal scale or the separation of the marks. -/
theorem jetTwoMark_geometric_sum_le (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1)
    (j k l : ℕ) :
    (∑ i ∈ Finset.Icc (max k l) j,
      q ^ (j - i) * q ^ (i - k) * q ^ (i - l)) ≤
        q ^ (j - min k l) / (1 - q) := by
  have hgeom : (∑ i ∈ Finset.Icc (max k l) j, q ^ (i - max k l)) ≤
      (1 - q)⁻¹ := by
    have ht : (∑ i ∈ Finset.range (j + 1), q ^ i) ≤ (1 - q)⁻¹ := by
      rw [← one_div]
      apply (le_div_iff₀ (sub_pos.mpr hq1)).mpr
      have hh := geom_sum_mul_neg q (j + 1)
      change (∑ i ∈ Finset.range (j + 1), q ^ i) * (1 - q) ≤ 1
      rw [hh]
      exact sub_le_self _ (pow_nonneg hq _)
    apply le_trans _ ht
    apply Finset.sum_le_sum_of_injOn (fun i => i - max k l)
    · intro i hi i' hi' he
      dsimp only at he
      have hh := Finset.mem_Icc.mp hi
      have hh' := Finset.mem_Icc.mp hi'
      omega
    · intro i hi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      have hh := Finset.mem_Icc.mp ha
      exact Finset.mem_range.mpr (by omega)
    · intro i hi
      exact le_refl _
    · intro i _ _
      exact pow_nonneg hq _
  calc
    _ = q ^ (j - min k l) *
        ∑ i ∈ Finset.Icc (max k l) j, q ^ (i - max k l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact jetTwoMark_decay_factorization q j i k l
        (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
    _ ≤ q ^ (j - min k l) * (1 - q)⁻¹ :=
      mul_le_mul_of_nonneg_left hgeom (pow_nonneg hq _)
    _ = _ := by rw [div_eq_mul_inv]

/-- An inhomogeneous second-variation inequality is solved by its exact
finite Duhamel sum. The initial zero is at the later marked scale. -/
theorem jetTwoMark_recurrence_sum_le (u : ℕ → ℝ) (q b : ℝ)
    (hq : 0 ≤ q) (k l : ℕ) (hzero : u (max k l) ≤ 0)
    (hstep : ∀ i, max k l ≤ i →
      u (i + 1) ≤ q * u i + b * q ^ (i - k) * q ^ (i - l)) :
    ∀ j, max k l ≤ j → u (j + 1) ≤
      b * ∑ i ∈ Finset.Icc (max k l) j,
        q ^ (j - i) * q ^ (i - k) * q ^ (i - l) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
      pow_zero, one_mul]
    have hs := hstep (max k l) le_rfl
    have hz := mul_nonpos_of_nonneg_of_nonpos hq hzero
    nlinarith only [hs, hz]
  | succ j hj ih =>
    have hs := (hstep (j + 1) (by omega)).trans
      (add_le_add (mul_le_mul_of_nonneg_left ih hq) (le_refl _))
    apply hs.trans_eq
    rw [Finset.sum_Icc_succ_top (by omega)]
    have he : (∑ i ∈ Finset.Icc (max k l) j,
        q ^ (j + 1 - i) * q ^ (i - k) * q ^ (i - l)) =
        q * ∑ i ∈ Finset.Icc (max k l) j,
          q ^ (j - i) * q ^ (i - k) * q ^ (i - l) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show j + 1 - i = (j - i) + 1 by
        have := (Finset.mem_Icc.mp hi).2; omega, pow_succ]
      ring
    rw [he, Nat.sub_self, pow_zero]
    ring

/-- Uniform two-mark short memory from the full second-variation
recurrence, including any carry-normalization contributions in `b`. -/
theorem jetTwoMark_recurrence_bound (u : ℕ → ℝ) (q b : ℝ)
    (hq : 0 ≤ q) (hq1 : q < 1) (hb : 0 ≤ b) (k l : ℕ)
    (hzero : u (max k l) ≤ 0)
    (hstep : ∀ i, max k l ≤ i →
      u (i + 1) ≤ q * u i + b * q ^ (i - k) * q ^ (i - l))
    (j : ℕ) (hj : max k l ≤ j) :
    u (j + 1) ≤ (b / (1 - q)) * q ^ (j - min k l) := by
  calc
    _ ≤ b * ∑ i ∈ Finset.Icc (max k l) j,
        q ^ (j - i) * q ^ (i - k) * q ^ (i - l) :=
      jetTwoMark_recurrence_sum_le u q b hq k l hzero hstep j hj
    _ ≤ b * (q ^ (j - min k l) / (1 - q)) :=
      mul_le_mul_of_nonneg_left (jetTwoMark_geometric_sum_le q hq hq1 j k l) hb
    _ = _ := by ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetTwoMark_decay_factorization`

```lean
theorem jetTwoMark_decay_factorization (q: ℝ) (j i k l: ℕ)
 (hi: max k l ≤ i) (hij: i ≤ j):
 q ^ (j - i) * q ^ (i - k) * q ^ (i - l) =
 q ^ (j - min k l) * q ^ (i - max k l)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetTwoMark_geometric_sum_le`

```lean
theorem jetTwoMark_geometric_sum_le (q: ℝ) (hq: 0 ≤ q) (hq1 : q < 1)
 (j k l: ℕ):
 (∑ i ∈ Finset.Icc (max k l) j,
 q ^ (j - i) * q ^ (i - k) * q ^ (i - l)) ≤
 q ^ (j - min k l) / (1 - q)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetTwoMark_recurrence_sum_le`

```lean
theorem jetTwoMark_recurrence_sum_le (u: ℕ → ℝ) (q b: ℝ)
 (hq: 0 ≤ q) (k l: ℕ) (hzero: u (max k l) ≤ 0)
 (hstep: ∀ i, max k l ≤ i →
 u (i + 1) ≤ q * u i + b * q ^ (i - k) * q ^ (i - l)):
 ∀ j, max k l ≤ j → u (j + 1) ≤
 b * ∑ i ∈ Finset.Icc (max k l) j,
 q ^ (j - i) * q ^ (i - k) * q ^ (i - l)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetTwoMark_recurrence_bound`

```lean
theorem jetTwoMark_recurrence_bound (u: ℕ → ℝ) (q b: ℝ)
 (hq: 0 ≤ q) (hq1 : q < 1) (hb: 0 ≤ b) (k l: ℕ)
 (hzero: u (max k l) ≤ 0)
 (hstep: ∀ i, max k l ≤ i →
 u (i + 1) ≤ q * u i + b * q ^ (i - k) * q ^ (i - l))
 (j: ℕ) (hj: max k l ≤ j):
 u (j + 1) ≤ (b / (1 - q)) * q ^ (j - min k l)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
