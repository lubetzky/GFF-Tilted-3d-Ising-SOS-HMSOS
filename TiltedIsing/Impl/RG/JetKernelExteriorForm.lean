-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelAntisymmetrize
import Mathlib.Tactic

/-! # Exact exterior projection on low-family forms

§5.4.1 [`sec:infrared-scales`]. The normalized exterior
projection acts on both positions and derivative labels. Its action on
independent low tests is an alternating average, with both factorials
retained. All exchanges of a finite permutation sum and an infinite
position sum below require actual summability.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The factorial-normalized form of an ordered coefficient family,
before imposing antisymmetry. -/
@[expose] noncomputable def jetCoefficientLowForm (f : JetCoefficients)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) : ℂ :=
  (Nat.factorial (n + 2) : ℂ)⁻¹ * ∑ a : Fin (n + 2) → JetLeg,
    ∑' x : Fin (n + 2) → ℤ × ℤ,
      f (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)

/-- Reindexing positions and all derivative labels transfers an
occurrence permutation exactly to the independent test families. -/
theorem jetCoefficientLowForm_reindex (f : JetCoefficients)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2))
    (π : Equiv.Perm (Fin (n + 2))) :
    (∑ a : Fin (n + 2) → JetLeg, ∑' x : Fin (n + 2) → ℤ × ℤ,
      f (n + 2) (a ∘ π) (x ∘ π) * ∏ i, φ.jetValue i (a i) (x i)) =
    ∑ a : Fin (n + 2) → JetLeg, ∑' x : Fin (n + 2) → ℤ × ℤ,
      f (n + 2) a x * ∏ i,
        JetLowFamily.jetValue (fun j => φ (π j)) i (a i) (x i) := by
  rw [← (jetOccurrencePermute (A := JetLeg) π).sum_comp
    (fun a => ∑' x : Fin (n + 2) → ℤ × ℤ,
      f (n + 2) a x * ∏ i,
        JetLowFamily.jetValue (fun j => φ (π j)) i (a i) (x i))]
  apply Finset.sum_congr rfl
  intro a _
  change (∑' x : Fin (n + 2) → ℤ × ℤ,
    f (n + 2) (a ∘ π) (x ∘ π) * ∏ i, φ.jetValue i (a i) (x i)) =
    ∑' x : Fin (n + 2) → ℤ × ℤ,
      f (n + 2) (a ∘ π) x * ∏ i,
        JetLowFamily.jetValue (fun j => φ (π j)) i ((a ∘ π) i) (x i)
  rw [← (jetOccurrencePermute (A := ℤ × ℤ) π).tsum_eq
    (fun x => f (n + 2) (a ∘ π) x * ∏ i,
      JetLowFamily.jetValue (fun j => φ (π j)) i ((a ∘ π) i) (x i))]
  apply tsum_congr
  intro x
  change _ = f (n + 2) (a ∘ π) (x ∘ π) *
    ∏ i, φ.jetValue (π i) (a (π i)) (x (π i))
  rw [Equiv.prod_comp π (fun i => φ.jetValue i (a i) (x i))]

/-- The form of the actual exterior projection is the normalized
alternating average of the ordered forms. Independent tests are not
silently identified, including when field labels repeat. -/
theorem jetCoefficientLowForm_antisymmetrize (f : JetCoefficients)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2))
    (hf : ∀ (π : Equiv.Perm (Fin (n + 2))) (a : Fin (n + 2) → JetLeg),
      Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
        f (n + 2) (a ∘ π) (x ∘ π) * ∏ i, φ.jetValue i (a i) (x i))) :
    jetCoefficientLowForm (jetAntisymmetrize f) n φ =
      (Nat.factorial (n + 2) : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
          jetCoefficientLowForm f n (fun i => φ (π i)) := by
  have ht (a : Fin (n + 2) → JetLeg) :
      (∑' x : Fin (n + 2) → ℤ × ℤ,
        jetAntisymmetrize f (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)) =
      (Nat.factorial (n + 2) : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
          ∑' x : Fin (n + 2) → ℤ × ℤ,
            f (n + 2) (a ∘ π) (x ∘ π) * ∏ i, φ.jetValue i (a i) (x i) := by
    simp only [jetAntisymmetrize, mul_assoc, Finset.sum_mul]
    rw [tsum_mul_left, Summable.tsum_finsetSum]
    · simp only [tsum_mul_left]
    · intro π _
      simpa only [mul_assoc] using (hf π a).mul_left (Equiv.Perm.sign π : ℂ)
  unfold jetCoefficientLowForm
  simp_rw [ht]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, jetCoefficientLowForm_reindex]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  ring

/-- On an already alternating kernel the ordered form is its actual
low form, with no change of normalization. -/
theorem JetKernel.coefficientLowForm_value {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) :
    jetCoefficientLowForm K.value n φ = K.lowForm n φ := rfl

/-- Exterior projection kills an equal-label coincident pair even when
the ordered input has no carrier laws. This is applied to the diagonal
Taylor term before taking its norm. -/
theorem jetAntisymmetrize_eq_zero_of_repeated
    (f : JetCoefficients) (n : ℕ) (a : Fin n → JetLeg)
    (x : Fin n → ℤ × ℤ) (i j : Fin n) (hij : i ≠ j)
    (ha : a i = a j) (hx : x i = x j) :
    jetAntisymmetrize f n a x = 0 := by
  have hea : a ∘ Equiv.swap i j = a :=
    funext (fun l => Equiv.apply_swap_eq_self ha l)
  have hex : x ∘ Equiv.swap i j = x :=
    funext (fun l => Equiv.apply_swap_eq_self hx l)
  have hh := jetAntisymmetrize_permute f n a x (Equiv.swap i j)
  rw [hea, hex, Equiv.Perm.sign_swap hij] at hh
  norm_num at hh
  linear_combination (1 / 2 : ℂ) * hh

/-- A diagonally supported ordered local term vanishes identically on
every repeated-label word after exterior projection. No Fermi-character
or arithmetic nonresonance hypothesis is involved. -/
theorem jetAntisymmetrize_diagonal_eq_zero_of_repeated
    (f : JetCoefficients) (n : ℕ)
    (hf : ∀ (b : Fin n → JetLeg) (y : Fin n → ℤ × ℤ),
      ¬ (∀ i j, y i = y j) → f n b y = 0)
    (a : Fin n → JetLeg) (i j : Fin n) (hij : i ≠ j)
    (ha : a i = a j) (x : Fin n → ℤ × ℤ) :
    jetAntisymmetrize f n a x = 0 := by
  by_cases hd : ∀ i j, x i = x j
  · exact jetAntisymmetrize_eq_zero_of_repeated f n a x i j hij ha (hd i j)
  · have hz (π : Equiv.Perm (Fin n)) : f n (a ∘ π) (x ∘ π) = 0 := by
      apply hf
      intro h
      apply hd
      intro l m
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        h (π.symm l) (π.symm m)
    simp only [jetAntisymmetrize, hz, mul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetCoefficientLowForm_reindex`

```lean
theorem jetCoefficientLowForm_reindex (f: JetCoefficients)
 {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2))
 (π : Equiv.Perm (Fin (n + 2))):
 (∑ a: Fin (n + 2) → JetLeg, ∑' x: Fin (n + 2) → ℤ × ℤ,
 f (n + 2) (a ∘ π) (x ∘ π) * ∏ i, φ.jetValue i (a i) (x i)) =
 ∑ a: Fin (n + 2) → JetLeg, ∑' x: Fin (n + 2) → ℤ × ℤ,
 f (n + 2) a x * ∏ i,
 JetLowFamily.jetValue (fun j => φ (π j)) i (a i) (x i)
```

Quantifiers: every displayed binder, in its displayed order.
Ordered coefficient carrier: `f` is arbitrary, before exterior projection.
Tests and degree: `n,φ,π` are as displayed when present.
Convergence: `hf` in the form-transfer theorem permits the finite-sum/infinite-sum exchange; in the diagonal theorem it is exactly the diagonal support condition.
Pauli clauses: `i,j,hij,ha,hx` record the equal-label coincident pair when present; no arithmetic premise occurs.
Conclusion: the entire proposition after the final binder colon.

### `jetCoefficientLowForm_antisymmetrize`

```lean
theorem jetCoefficientLowForm_antisymmetrize (f: JetCoefficients)
 {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2))
 (hf: ∀ (π : Equiv.Perm (Fin (n + 2))) (a: Fin (n + 2) → JetLeg),
 Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 f (n + 2) (a ∘ π) (x ∘ π) * ∏ i, φ.jetValue i (a i) (x i))):
 jetCoefficientLowForm (jetAntisymmetrize f) n φ =
 (Nat.factorial (n + 2): ℂ)⁻¹ *
 ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
 jetCoefficientLowForm f n (fun i => φ (π i))
```

Quantifiers: every displayed binder, in its displayed order.
Ordered coefficient carrier: `f` is arbitrary, before exterior projection.
Tests and degree: `n,φ,π` are as displayed when present.
Convergence: `hf` in the form-transfer theorem permits the finite-sum/infinite-sum exchange; in the diagonal theorem it is exactly the diagonal support condition.
Pauli clauses: `i,j,hij,ha,hx` record the equal-label coincident pair when present; no arithmetic premise occurs.
Conclusion: the entire proposition after the final binder colon.

### `JetKernel.coefficientLowForm_value`

```lean
theorem JetKernel.coefficientLowForm_value {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2)):
 jetCoefficientLowForm K.value n φ = K.lowForm n φ
```

Quantifiers: every displayed binder, in its displayed order.
Ordered coefficient carrier: `f` is arbitrary, before exterior projection.
Tests and degree: `n,φ,π` are as displayed when present.
Convergence: `hf` in the form-transfer theorem permits the finite-sum/infinite-sum exchange; in the diagonal theorem it is exactly the diagonal support condition.
Pauli clauses: `i,j,hij,ha,hx` record the equal-label coincident pair when present; no arithmetic premise occurs.
Conclusion: the entire proposition after the final binder colon.

### `jetAntisymmetrize_eq_zero_of_repeated`

```lean
theorem jetAntisymmetrize_eq_zero_of_repeated
 (f: JetCoefficients) (n: ℕ) (a: Fin n → JetLeg)
 (x: Fin n → ℤ × ℤ) (i j: Fin n) (hij: i ≠ j)
 (ha: a i = a j) (hx: x i = x j):
 jetAntisymmetrize f n a x = 0
```

Quantifiers: every displayed binder, in its displayed order.
Ordered coefficient carrier: `f` is arbitrary, before exterior projection.
Tests and degree: `n,φ,π` are as displayed when present.
Convergence: `hf` in the form-transfer theorem permits the finite-sum/infinite-sum exchange; in the diagonal theorem it is exactly the diagonal support condition.
Pauli clauses: `i,j,hij,ha,hx` record the equal-label coincident pair when present; no arithmetic premise occurs.
Conclusion: the entire proposition after the final binder colon.

### `jetAntisymmetrize_diagonal_eq_zero_of_repeated`

```lean
theorem jetAntisymmetrize_diagonal_eq_zero_of_repeated
 (f: JetCoefficients) (n: ℕ)
 (hf: ∀ (b: Fin n → JetLeg) (y: Fin n → ℤ × ℤ),
 ¬ (∀ i j, y i = y j) → f n b y = 0)
 (a: Fin n → JetLeg) (i j: Fin n) (hij: i ≠ j)
 (ha: a i = a j) (x: Fin n → ℤ × ℤ):
 jetAntisymmetrize f n a x = 0
```

Quantifiers: every displayed binder, in its displayed order.
Ordered coefficient carrier: `f` is arbitrary, before exterior projection.
Tests and degree: `n,φ,π` are as displayed when present.
Convergence: `hf` in the form-transfer theorem permits the finite-sum/infinite-sum exchange; in the diagonal theorem it is exactly the diagonal support condition.
Pauli clauses: `i,j,hij,ha,hx` record the equal-label coincident pair when present; no arithmetic premise occurs.
Conclusion: the entire proposition after the final binder colon.
-/
