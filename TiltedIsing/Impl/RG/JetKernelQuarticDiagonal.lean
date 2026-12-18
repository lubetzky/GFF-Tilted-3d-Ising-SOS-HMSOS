-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelExteriorForm
public import TiltedIsing.Impl.RG.JetKernelQuarticOnsiteUniqueness
public import TiltedIsing.Impl.RG.JetKernelQuarticReadoutAssembly
import Mathlib.Tactic

/-! # Exterior projection of the collapsed quartic diagonal

§5.4.1 [`sec:infrared-scales`]. The diagonal Taylor term is restored
as an ordered kernel and exterior projected before any absolute value.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The collapsed ordered quartic rows. Their scalar coefficient is the
zero-jet coefficient sum, written using its exact symbol-at-zero value. -/
@[expose] noncomputable def JetKernel.quarticDiagonalRelative
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ
  | 3, a, z => if (∀ i, (a i).2 = JetMultiIndex.zero) ∧ (∀ i, z.val i = 0) then
      K.symbol 3 (fun i => (a i).1) 0 else 0
  | _, _, _ => 0

/-- The actual covariant alternating collapsed diagonal. -/
@[expose] noncomputable def JetKernel.quarticDiagonal
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) : JetKernel p :=
  JetKernel.ofRelative p K.quarticDiagonalRelative

/-- The quartic diagonal has no other degree. -/
theorem JetKernel.quarticDiagonal_value_of_degree_ne
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (n : ℕ) (hn : n ≠ 4)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    K.quarticDiagonal.value n a x = 0 := by
  apply JetKernel.ofRelative_support_pred p K.quarticDiagonalRelative
    (fun {d} _ => d = 4) (by intro d b π; rfl) ?_ n a x hn
  intro d b z hd
  rcases d with _ | _ | _ | _ | d <;> simp_all [JetKernel.quarticDiagonalRelative]

/-- Exterior projection preserves the zero-jet support of the diagonal. -/
theorem JetKernel.quarticDiagonal_value_of_nonzero_jet
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (a : Fin 4 → JetLeg)
    (ha : ∃ i, (a i).2 ≠ JetMultiIndex.zero) (x : Fin 4 → ℤ × ℤ) :
    K.quarticDiagonal.value 4 a x = 0 := by
  apply JetKernel.ofRelative_support_pred p K.quarticDiagonalRelative
    (fun {d} b => ∀ i : Fin d, (b i).2 = JetMultiIndex.zero) ?_ ?_ 4 a x
      (by simpa only [not_forall] using ha)
  · intro d b π
    constructor
    · intro hb i
      simpa only [Function.comp_apply, π.apply_symm_apply] using hb (π.symm i)
    · intro hb i
      exact hb (π i)
  · intro d b z hb
    rcases d with _ | _ | _ | _ | d <;> simp_all [JetKernel.quarticDiagonalRelative]

/-- Before exterior projection the restored diagonal has on-site support. -/
theorem JetKernel.quarticDiagonal_restore_off_diagonal
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (n : ℕ) (a : Fin n → JetLeg)
    (x : Fin n → ℤ × ℤ) (hx : ¬ ∀ i j, x i = x j) :
    jetRestoreRelative p K.quarticDiagonalRelative n a x = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [jetRestoreRelative]
    split_ifs
    · suffices K.quarticDiagonalRelative n a ⟨fun i => x i - x 0, by ext <;> simp⟩ = 0 by rw [this, zero_mul]
      rcases n with _ | _ | _ | n
      · rfl
      · rfl
      · rfl
      · cases n with
        | zero =>
          simp only [JetKernel.quarticDiagonalRelative]
          apply if_neg
          intro hh
          apply hx
          intro i j
          have hi := hh.2 i
          have hj := hh.2 j
          exact (sub_eq_zero.mp hi).trans (sub_eq_zero.mp hj).symm
        | succ n => rfl
    · rfl

/-- The actual exterior diagonal is on-site. -/
theorem JetKernel.quarticDiagonal_isOnsite
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) : K.quarticDiagonal.IsOnsite := by
  intro n a x hx
  change (Nat.factorial n : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
    (Equiv.Perm.sign π : ℂ) * jetRestoreRelative p K.quarticDiagonalRelative n (a ∘ π) (x ∘ π) = 0
  have hz (π : Equiv.Perm (Fin n)) :
      jetRestoreRelative p K.quarticDiagonalRelative n (a ∘ π) (x ∘ π) = 0 := by
    apply K.quarticDiagonal_restore_off_diagonal
    intro h
    exact hx ((jetDiagonal_comp x π).mp h)
  simp only [hz, mul_zero, Finset.sum_const_zero]

/-- Repeated labels cancel on the complete collapsed diagonal,
independently of whether their total Fermi momentum is reciprocal. -/
theorem JetKernel.quarticDiagonal_repeated_eq_zero
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (a : Fin 4 → JetLeg)
    (i j : Fin 4) (hij : i ≠ j) (ha : a i = a j) (x : Fin 4 → ℤ × ℤ) :
    K.quarticDiagonal.value 4 a x = 0 := by
  exact jetAntisymmetrize_diagonal_eq_zero_of_repeated
    (jetRestoreRelative p K.quarticDiagonalRelative) 4
    (fun b y hy => K.quarticDiagonal_restore_off_diagonal 4 b y hy) a i j hij ha x

/-- The collapsed exterior diagonal is determined by its single
canonical coefficient, with no flavor-decoration or nonresonance premise. -/
theorem JetKernel.quarticDiagonal_eq_canonical
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    K.quarticDiagonal = jetLocalQuartic p (K.quarticDiagonal.value 4 jetQuarticWord 0) :=
  K.quarticDiagonal.quartic_onsite_eq K.quarticDiagonal_isOnsite
    K.quarticDiagonal_value_of_degree_ne K.quarticDiagonal_value_of_nonzero_jet

/-- The canonical coefficient survives exterior restoration exactly.
Only the canonical word, whose Fermi character is trivial, is used. -/
theorem JetKernel.quarticDiagonal_canonical
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) :
    K.quarticDiagonal.value 4 jetQuarticWord 0 = K.symbol 3 id 0 := by
  have hzero : InfraredReciprocalMomentum
      (jetWordMomentum p (fun i : Fin 4 => (id i, JetMultiIndex.zero)) +
        jetQuasiMomentum id (0 : Fin 4 → ℝ × ℝ)) := by
    rw [show (fun i : Fin 4 => (id i, JetMultiIndex.zero)) = jetQuarticWord from rfl,
      jetQuarticWord_momentum]
    simpa [jetQuasiMomentum] using
      (show InfraredReciprocalMomentum (0 : ℝ × ℝ) from ⟨0, 0, by ext <;> simp⟩)
  have hrest (π : Equiv.Perm (Fin 4)) :
      jetRestoreRelative p K.quarticDiagonalRelative 4 (jetQuarticWord ∘ π) ((0 : Fin 4 → ℤ × ℤ) ∘ π) =
        K.symbol 3 (fun i => π i) 0 := by
    have hb := (jetBalanced_comp jetQuarticWord π).mpr jetQuarticWord_balanced
    simp only [jetRestoreRelative]
    rw [if_pos ⟨by norm_num, by decide, hb⟩]
    simp [JetKernel.quarticDiagonalRelative, jetQuarticWord,
      renormalizedLatticeCharacter, sourceMomentumDot, rgIntegerDisplacement]
  have hsym (π : Equiv.Perm (Fin 4)) : K.symbol 3 (fun i => π i) 0 =
      (Equiv.Perm.sign π : ℂ) * K.symbol 3 id 0 := by
    have hh := K.symbol_permute 3 id 0 hzero π
    rw [show id ∘ (π : Fin 4 → Fin 4) = (fun i => π i) from rfl,
      show (0 : Fin 4 → ℝ × ℝ) ∘ π = 0 from rfl] at hh
    exact hh
  change (Nat.factorial 4 : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin 4),
    (Equiv.Perm.sign π : ℂ) *
      jetRestoreRelative p K.quarticDiagonalRelative 4 (jetQuarticWord ∘ π) ((0 : Fin 4 → ℤ × ℤ) ∘ π) = _
  have hterm (π : Equiv.Perm (Fin 4)) :
      (Equiv.Perm.sign π : ℂ) * jetRestoreRelative p K.quarticDiagonalRelative 4
        (jetQuarticWord ∘ π) ((0 : Fin 4 → ℤ × ℤ) ∘ π) = K.symbol 3 id 0 := by
    rw [hrest, hsym]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

/-- The complete collapsed exterior term is the actual source quartic
readout, on every label word and at every unpinned position. -/
theorem JetKernel.quarticDiagonal_eq_localReadout
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (s : ℝ) :
    K.quarticDiagonal = jetLocalQuartic p (K.localReadout s).quartic := by
  rw [K.quarticDiagonal_eq_canonical, K.quarticDiagonal_canonical]
  rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.quarticDiagonal_value_of_degree_ne`

```lean
theorem JetKernel.quarticDiagonal_value_of_degree_ne
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (n: ℕ) (hn: n ≠ 4)
 (a: Fin n → JetLeg) (x: Fin n → ℤ × ℤ):
 K.quarticDiagonal.value n a x = 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quarticDiagonal_value_of_nonzero_jet`

```lean
theorem JetKernel.quarticDiagonal_value_of_nonzero_jet
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (a: Fin 4 → JetLeg)
 (ha: ∃ i, (a i).2 ≠ JetMultiIndex.zero) (x: Fin 4 → ℤ × ℤ):
 K.quarticDiagonal.value 4 a x = 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quarticDiagonal_restore_off_diagonal`

```lean
theorem JetKernel.quarticDiagonal_restore_off_diagonal
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (n: ℕ) (a: Fin n → JetLeg)
 (x: Fin n → ℤ × ℤ) (hx: ¬ ∀ i j, x i = x j):
 jetRestoreRelative p K.quarticDiagonalRelative n a x = 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quarticDiagonal_isOnsite`

```lean
theorem JetKernel.quarticDiagonal_isOnsite
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p): K.quarticDiagonal.IsOnsite
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quarticDiagonal_repeated_eq_zero`

```lean
theorem JetKernel.quarticDiagonal_repeated_eq_zero
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (a: Fin 4 → JetLeg)
 (i j: Fin 4) (hij: i ≠ j) (ha: a i = a j) (x: Fin 4 → ℤ × ℤ):
 K.quarticDiagonal.value 4 a x = 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quarticDiagonal_eq_canonical`

```lean
theorem JetKernel.quarticDiagonal_eq_canonical
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p):
 K.quarticDiagonal = jetLocalQuartic p (K.quarticDiagonal.value 4 jetQuarticWord 0)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quarticDiagonal_canonical`

```lean
theorem JetKernel.quarticDiagonal_canonical
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p):
 K.quarticDiagonal.value 4 jetQuarticWord 0 = K.symbol 3 id 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.quarticDiagonal_eq_localReadout`

```lean
theorem JetKernel.quarticDiagonal_eq_localReadout
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (s: ℝ):
 K.quarticDiagonal = jetLocalQuartic p (K.localReadout s).quartic
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
