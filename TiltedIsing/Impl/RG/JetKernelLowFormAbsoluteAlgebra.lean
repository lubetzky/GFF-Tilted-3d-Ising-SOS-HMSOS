-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOrderedPermutedTests
public import TiltedIsing.Impl.RG.JetKernelLocalNorm
import Mathlib.Tactic

/-! # Low-form algebra from actual absolute coefficient pairings

 The Taylor remainder has summable ordered
rows before exterior projection. This supplies the exact low-form
linearity without assuming another scale norm for the restored output.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Restored exterior rows have absolutely convergent full sector forms
from their actual relative masses and one summable test occurrence. -/
theorem JetKernel.ofRelative_lowForm_sector_summable
    (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (hf : ∀ a : Fin (n + 2) → JetLeg,
      Summable (fun z : RGAnchoredPositionTuple (n + 1) => ‖f (n + 1) a z‖))
    (a : Fin (n + 2) → JetLeg) :
    Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
      ‖(JetKernel.ofRelative p f).value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖) := by
  have hs (π : Equiv.Perm (Fin (n + 2))) :=
    (jetRestoreRelative_permuted_low_summable p f n φ hφ π a (hf (a ∘ π))).mul_left (Equiv.Perm.sign π : ℂ)
  have hsum := (summable_sum (s := Finset.univ) (fun (π : Equiv.Perm (Fin (n + 2))) _ => hs π)).mul_left (Nat.factorial (n + 2) : ℂ)⁻¹
  apply summable_norm_iff.mpr
  apply hsum.congr
  intro x
  change (Nat.factorial (n + 2) : ℂ)⁻¹ *
      (∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
        (jetRestoreRelative p f (n + 2) (a ∘ π) (x ∘ π) * ∏ i, φ.jetValue i (a i) (x i))) =
    ((Nat.factorial (n + 2) : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (n + 2)), (Equiv.Perm.sign π : ℂ) *
        jetRestoreRelative p f (n + 2) (a ∘ π) (x ∘ π)) * ∏ i, φ.jetValue i (a i) (x i)
  rw [mul_assoc, Finset.sum_mul]
  simp only [mul_assoc]

/-- Exact low-form additivity from the two actual sector convergence
proofs, without an additional output-norm hypothesis. -/
theorem JetKernel.lowForm_add_of_sector_summable
    {p : Fin 2 → ℝ × ℝ} (K L : JetKernel p) {R : ℝ}
    (n : ℕ) (φ : JetLowFamily R (n + 2))
    (hK : ∀ a, Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
      K.value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)))
    (hL : ∀ a, Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
      L.value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i))) :
    (K.add L).lowForm n φ = K.lowForm n φ + L.lowForm n φ := by
  have he (a : Fin (n + 2) → JetLeg) :
      (∑' x : Fin (n + 2) → ℤ × ℤ,
        (K.value (n + 2) a x + L.value (n + 2) a x) * ∏ i, φ.jetValue i (a i) (x i)) =
      (∑' x : Fin (n + 2) → ℤ × ℤ,
        K.value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)) +
      (∑' x : Fin (n + 2) → ℤ × ℤ,
        L.value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)) := by
    simp_rw [add_mul]
    exact (hK a).tsum_add (hL a)
  simp only [JetKernel.lowForm, JetKernel.add, he, Finset.sum_add_distrib, mul_add]

/-- In degree four the source localization is exactly its canonical
quartic component, including every derivative and field-label word. -/
theorem JetKernel.localize_lowForm_quartic
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients)
    {R : ℝ} (φ : JetLowFamily R 4) :
    (JetKernel.localize p s l).lowForm 2 φ = (jetLocalQuartic p l.quartic).lowForm 2 φ := by
  have hv (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
      (JetKernel.localize p s l).value 4 a x = (jetLocalQuartic p l.quartic).value 4 a x := by
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
  simp only [JetKernel.lowForm, hv]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `JetKernel.ofRelative_lowForm_sector_summable`

```lean
theorem JetKernel.ofRelative_lowForm_sector_summable
 (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
 (hf: ∀ a: Fin (n + 2) → JetLeg,
 Summable (fun z: RGAnchoredPositionTuple (n + 1) => ‖f (n + 1) a z‖))
 (a: Fin (n + 2) → JetLeg):
 Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 ‖(JetKernel.ofRelative p f).value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.lowForm_add_of_sector_summable`

```lean
theorem JetKernel.lowForm_add_of_sector_summable
 {p: Fin 2 → ℝ × ℝ} (K L: JetKernel p) {R: ℝ}
 (n: ℕ) (φ : JetLowFamily R (n + 2))
 (hK: ∀ a, Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 K.value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)))
 (hL: ∀ a, Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 L.value (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i))):
 (K.add L).lowForm n φ = K.lowForm n φ + L.lowForm n φ
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.localize_lowForm_quartic`

```lean
theorem JetKernel.localize_lowForm_quartic
 (p: Fin 2 → ℝ × ℝ) (s: ℝ) (l: JetLocalCoefficients)
 {R: ℝ} (φ : JetLowFamily R 4):
 (JetKernel.localize p s l).lowForm 2 φ = (jetLocalQuartic p l.quartic).lowForm 2 φ
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
