-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOrderedForm
public import TiltedIsing.Impl.RG.JetKernelRelativeMass
import Mathlib.Tactic

/-! # Exterior restoration of absolutely summable ordered rows
 Relative Taylor rows have absolutely
convergent unpinned forms even after an occurrence permutation. The
single summable test occurrence is retained throughout.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Relative restoration has the full translation character before
exterior projection. -/
theorem jetRestoreRelative_translate
    (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (z : ℤ × ℤ) :
    jetRestoreRelative p f n a (fun i => x i + z) =
      jetRestoreRelative p f n a x * renormalizedLatticeCharacter (jetWordMomentum p a) z := by
  cases n with
  | zero => simp only [jetRestoreRelative, zero_mul]
  | succ n =>
    simp only [jetRestoreRelative, add_sub_add_right_eq_sub]
    split_ifs
    · rw [jetLatticeCharacter_add, mul_assoc]
    · simp only [zero_mul]

/-- Re-anchoring an occurrence permutation preserves summability of
an ordered restored row, independently of its signs and character. -/
theorem jetRestoreRelative_permuted_pinned_summable
    (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) (π : Equiv.Perm (Fin (n + 1)))
    (hf : Summable (fun z : RGAnchoredPositionTuple n => ‖f n (a ∘ π) z‖)) :
    Summable (fun z : RGAnchoredPositionTuple n =>
      ‖jetRestoreRelative p f (n + 1) (a ∘ π) (z.val ∘ π)‖) := by
  have hs := hf.comp_injective (jetRelativePermute π).injective
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro z
  simp only [jetRestoreRelative]
  split_ifs
  · rw [norm_mul, renormalizedLatticeCharacter_norm, mul_one]
    exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg (f n (a ∘ π) (jetRelativePermute π z))

/-- Every permuted ordered row has an absolutely convergent full form,
with only the original first occurrence assumed summable. -/
theorem jetRestoreRelative_permuted_low_summable
    (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (π : Equiv.Perm (Fin (n + 2))) (a : Fin (n + 2) → JetLeg)
    (hf : Summable (fun z : RGAnchoredPositionTuple (n + 1) => ‖f (n + 1) (a ∘ π) z‖)) :
    Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
      jetRestoreRelative p f (n + 2) (a ∘ π) (x ∘ π) * ∏ i, φ.jetValue i (a i) (x i)) := by
  let F := fun x : Fin (n + 2) → ℤ × ℤ => ∏ i : Fin (n + 1), φ.jetValue i.succ (a i.succ) (x i.succ)
  let M := fun i : Fin (n + 1) =>
    ∫ q, ‖((φ i.succ (a i.succ).1).jet (a i.succ).2).density q‖
      ∂((φ i.succ (a i.succ).1).jet (a i.succ).2).spectralMeasure
  have hF (x : Fin (n + 2) → ℤ × ℤ) : ‖F x‖ ≤ ∏ i, M i := by
    dsimp only [F]
    rw [norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    exact ((φ i.succ (a i.succ).1).jet (a i.succ).2).norm_value_le _
  have ht (x : Fin (n + 2) → ℤ × ℤ) (z : ℤ × ℤ) :
      ‖jetRestoreRelative p f (n + 2) (a ∘ π) ((fun i => x i + z) ∘ π)‖ =
        ‖jetRestoreRelative p f (n + 2) (a ∘ π) (x ∘ π)‖ := by
    rw [show ((fun i => x i + z) ∘ π) = (fun i => (x ∘ π) i + z) from rfl,
      jetRestoreRelative_translate, norm_mul, renormalizedLatticeCharacter_norm, mul_one]
  have hs := jetCoefficient_sectorForm_summable (n + 1)
    (fun x => jetRestoreRelative p f (n + 2) (a ∘ π) (x ∘ π)) ht
    (jetRestoreRelative_permuted_pinned_summable p f (n + 1) a π hf)
    (fun x => φ.jetValue 0 (a 0) x) (hφ (a 0)) F (∏ i, M i) hF
  apply hs.of_norm.congr
  intro x
  rw [Fin.prod_univ_succ]
  dsimp only [F]
  ring

/-- The actual exterior-restored low form is its finite alternating
average of ordered forms, with every interchange justified. -/
theorem JetKernel.ofRelative_lowForm_eq_exterior_average
    (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (hf : ∀ a : Fin (n + 2) → JetLeg,
      Summable (fun z : RGAnchoredPositionTuple (n + 1) => ‖f (n + 1) a z‖)) :
    (JetKernel.ofRelative p f).lowForm n φ =
      (Nat.factorial (n + 2) : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (n + 2)),
        (Equiv.Perm.sign π : ℂ) * jetCoefficientLowForm (jetRestoreRelative p f) n (fun i => φ (π i)) := by
  exact jetCoefficientLowForm_antisymmetrize (jetRestoreRelative p f) n φ
    (fun π a => jetRestoreRelative_permuted_low_summable p f n φ hφ π a (hf (a ∘ π)))

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetRestoreRelative_translate`

```lean
theorem jetRestoreRelative_translate
 (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 (n: ℕ) (a: Fin n → JetLeg) (x: Fin n → ℤ × ℤ) (z: ℤ × ℤ):
 jetRestoreRelative p f n a (fun i => x i + z) =
 jetRestoreRelative p f n a x * renormalizedLatticeCharacter (jetWordMomentum p a) z
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetRestoreRelative_permuted_pinned_summable`

```lean
theorem jetRestoreRelative_permuted_pinned_summable
 (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 (n: ℕ) (a: Fin (n + 1) → JetLeg) (π : Equiv.Perm (Fin (n + 1)))
 (hf: Summable (fun z: RGAnchoredPositionTuple n => ‖f n (a ∘ π) z‖)):
 Summable (fun z: RGAnchoredPositionTuple n =>
 ‖jetRestoreRelative p f (n + 1) (a ∘ π) (z.val ∘ π)‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetRestoreRelative_permuted_low_summable`

```lean
theorem jetRestoreRelative_permuted_low_summable
 (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
 (π : Equiv.Perm (Fin (n + 2))) (a: Fin (n + 2) → JetLeg)
 (hf: Summable (fun z: RGAnchoredPositionTuple (n + 1) => ‖f (n + 1) (a ∘ π) z‖)):
 Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 jetRestoreRelative p f (n + 2) (a ∘ π) (x ∘ π) * ∏ i, φ.jetValue i (a i) (x i))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.ofRelative_lowForm_eq_exterior_average`

```lean
theorem JetKernel.ofRelative_lowForm_eq_exterior_average
 (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
 (hf: ∀ a: Fin (n + 2) → JetLeg,
 Summable (fun z: RGAnchoredPositionTuple (n + 1) => ‖f (n + 1) a z‖)):
 (JetKernel.ofRelative p f).lowForm n φ =
 (Nat.factorial (n + 2): ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (n + 2)),
 (Equiv.Perm.sign π : ℂ) * jetCoefficientLowForm (jetRestoreRelative p f) n (fun i => φ (π i))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
