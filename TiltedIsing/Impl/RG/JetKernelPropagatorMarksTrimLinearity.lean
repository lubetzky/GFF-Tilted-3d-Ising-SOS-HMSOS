-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
public import TiltedIsing.Impl.RG.JetKernelTrimAdd
public import TiltedIsing.Impl.RG.JetKernelPretrimComparison
import Mathlib.Tactic

/-! # Scalar and finite-sum linearity for the perturbation polynomial
 Scalar transport is exact even before
convergence hypotheses; addition uses the proved finite-norm Taylor
summability. These facts let finite interpolation pass through R.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Scalar multiplication commutes with the quadratic Taylor formula. -/
theorem jetPropagatorMark_quadraticTrim_smul
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (c : ℂ)
    (D : InfraredShellData) (k : ℕ) (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
    (K.smul c).quadraticTrimCoefficient D k a y = c * K.quadraticTrimCoefficient D k a y := by
  unfold JetKernel.quadraticTrimCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs
  · simp only [JetKernel.smul, mul_assoc, tsum_mul_left]
  · exact (mul_zero c).symm

/-- Scalar multiplication commutes with the quartic telescope formula. -/
theorem jetPropagatorMark_quarticTrim_smul
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (c : ℂ)
    (D : InfraredShellData) (k : ℕ) (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
    (K.smul c).quarticTrimCoefficient D k a x = c * K.quarticTrimCoefficient D k a x := by
  unfold JetKernel.quarticTrimCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro z
    split_ifs <;> simp [JetKernel.smul, mul_assoc]
  · exact (mul_zero c).symm

/-- Restoring the character and alternating the output are scalar-linear. -/
theorem jetPropagatorMark_ofRelative_smul (p : Fin 2 → ℝ × ℝ) (c : ℂ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ) :
    JetKernel.ofRelative p (fun n a x => c * f n a x) = (JetKernel.ofRelative p f).smul c := by
  have hr : ∀ n a x, jetRestoreRelative p (fun n a x => c * f n a x) n a x =
      c * jetRestoreRelative p f n a x := by
    intro n a x
    cases n with
    | zero => simp [jetRestoreRelative]
    | succ n => simp only [jetRestoreRelative]; split_ifs <;> ring
  apply JetKernel.ext_value
  funext n a x
  change jetAntisymmetrize _ n a x = c * jetAntisymmetrize _ n a x
  simp only [jetAntisymmetrize, hr]
  have hsum : (∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
      (c * jetRestoreRelative p f n (a ∘ π) (x ∘ π))) =
      c * ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
        jetRestoreRelative p f n (a ∘ π) (x ∘ π) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    ring
  rw [hsum]
  ring

/-- The full carrier trimming map is scalar-linear. -/
theorem jetPropagatorMark_trim_smul
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (c : ℂ) (D : InfraredShellData) (k : ℕ) :
    (K.smul c).trim D k = (K.trim D k).smul c := by
  have ht : (K.smul c).trimRelativeCoefficients D k =
      fun n a x => c * K.trimRelativeCoefficients D k n a x := by
    funext n a x
    rcases n with _ | _ | _ | _ | n <;> simp only [JetKernel.trimRelativeCoefficients]
    all_goals (try split_ifs) <;> simp only [jetPropagatorMark_quadraticTrim_smul,
      jetPropagatorMark_quarticTrim_smul, mul_zero]
  unfold JetKernel.trim
  rw [ht, jetPropagatorMark_ofRelative_smul]
  apply JetKernel.ext_value
  funext n a x
  change (if jetIrrelevantWord a then c * K.value n a x else 0) + _ = _
  simp only [JetKernel.smul, JetKernel.add, JetKernel.retainIrrelevant]
  split_ifs <;> ring

/-- Trimming commutes with finite sums of finite-norm kernels. -/
theorem jetPropagatorMark_trim_sum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (u : Finset I) (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ i ∈ u, (K i).FiniteAt κ ρ s)
    (D : InfraredShellData) (k : ℕ) (hd : 2 * infraredScale D k ≤ 1) :
    (∑ i ∈ u, K i).trim D k = ∑ i ∈ u, (K i).trim D k := by
  have hz (L : JetKernel p) : L.smul 0 = 0 := by
    apply JetKernel.ext_value
    funext n a x
    exact zero_mul _
  have hzero : (0 : JetKernel p).trim D k = 0 := by
    have hh := jetPropagatorMark_trim_smul (JetKernel.zero p) 0 D k
    rw [hz, hz] at hh
    exact hh
  have hfin (v : Finset I) : (∀ i ∈ v, (K i).FiniteAt κ ρ s) →
      (∑ i ∈ v, K i).FiniteAt κ ρ s := by
    induction v using Finset.induction_on with
    | empty =>
      intro _
      change (JetKernel.zero p).normAt κ ρ s < ⊤
      rw [JetKernel.zero_normAt]
      exact ENNReal.zero_lt_top
    | @insert i v hi ih =>
      intro hv
      rw [Finset.sum_insert hi]
      exact (hv i (by simp)).add (ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))) hs.le
  revert hK
  induction u using Finset.induction_on with
  | empty => intro _; simpa only [Finset.sum_empty] using hzero
  | @insert i u hi ih =>
    intro hK
    have hf := hfin u (fun j hj => hK j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    rw [show (K i + ∑ j ∈ u, K j).trim D k = _ from
      JetKernel.trim_add_of_finiteAt (hK i (by simp)) hf hκ hρ hs D k hd]
    rw [ih (fun j hj => hK j (Finset.mem_insert_of_mem hj))]
    rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_quadraticTrim_smul`

```lean
theorem jetPropagatorMark_quadraticTrim_smul
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (c: ℂ)
 (D: InfraredShellData) (k: ℕ) (a: Fin 2 → JetLeg) (y: ℤ × ℤ):
 (K.smul c).quadraticTrimCoefficient D k a y = c * K.quadraticTrimCoefficient D k a y
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_quarticTrim_smul`

```lean
theorem jetPropagatorMark_quarticTrim_smul
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (c: ℂ)
 (D: InfraredShellData) (k: ℕ) (a: Fin 4 → JetLeg) (x: Fin 4 → ℤ × ℤ):
 (K.smul c).quarticTrimCoefficient D k a x = c * K.quarticTrimCoefficient D k a x
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_ofRelative_smul`

```lean
theorem jetPropagatorMark_ofRelative_smul (p: Fin 2 → ℝ × ℝ) (c: ℂ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ):
 JetKernel.ofRelative p (fun n a x => c * f n a x) = (JetKernel.ofRelative p f).smul c
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_trim_smul`

```lean
theorem jetPropagatorMark_trim_smul
 {p: Fin 2 → ℝ × ℝ} (K: JetKernel p) (c: ℂ) (D: InfraredShellData) (k: ℕ):
 (K.smul c).trim D k = (K.trim D k).smul c
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_trim_sum`

```lean
theorem jetPropagatorMark_trim_sum {I: Type*}
 {p: Fin 2 → ℝ × ℝ} (u: Finset I) (K: I → JetKernel p) (κ ρ s: ℝ)
 (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (hK: ∀ i ∈ u, (K i).FiniteAt κ ρ s)
 (D: InfraredShellData) (k: ℕ) (hd: 2 * infraredScale D k ≤ 1):
 (∑ i ∈ u, K i).trim D k = ∑ i ∈ u, (K i).trim D k
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
