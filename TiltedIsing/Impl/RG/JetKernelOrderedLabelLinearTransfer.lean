-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOrderedLabelAnchor
public import TiltedIsing.Impl.RG.JetKernelOrderedPermutedTests
import Mathlib.Tactic

/-! # Transfer of anchorwise subtraction through exterior restoration
 The trace character is common to every
coordinate-jet word of a field-label sector. Absolute convergence allows
anchorwise subtraction to pass through the trace and exterior average.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The actual finite derivative-word anchor trace is summable whenever
all ordered full coefficient pairings are absolutely convergent. -/
theorem jetRestoreRelative_label_trace_summable
    (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2))
    (α : Fin (n + 2) → Fin 4) (ha : Even (n + 2) ∧ InfraredBalancedLabels α)
    (hf : ∀ a : Fin (n + 2) → JetLeg,
      Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
        ‖jetRestoreRelative p f (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖)) :
    Summable (fun b : ℤ × ℤ =>
      renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
        ∑ m : Fin (n + 2) → JetMultiIndex, ∑' z : RGAnchoredPositionTuple (n + 1),
          f (n + 1) (fun i => (α i, m i)) z *
            jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val) := by
  have ht (m : Fin (n + 2) → JetMultiIndex) :
      Summable (fun b : ℤ × ℤ =>
        renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
          ∑' z : RGAnchoredPositionTuple (n + 1), f (n + 1) (fun i => (α i, m i)) z *
            jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val) := by
    have hh := (jetRestoreRelative_pairing_eq_anchor_of_summable p f (n + 1)
      (fun i => (α i, m i)) ⟨by omega, ha.1, ha.2⟩
      (fun x => ∏ i, φ.jetValue i (α i, m i) (x i)) (hf (fun i => (α i, m i)))).2
    simpa only [jetLowFamily_product_eq_translated,
      show jetWordMomentum p (fun i => (α i, m i)) =
        jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) from rfl] using hh
  simpa only [← Finset.mul_sum] using summable_sum (fun m _ => ht m)

/-- Anchorwise ordered subtraction transfers to the actual ordered
full forms, with its precise factorial normalization. -/
theorem jetCoefficientLowForm_restore_sub_of_anchor_pairings
    (p : Fin 2 → ℝ × ℝ)
    (f g d : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2))
    (hf : ∀ a, Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
      ‖jetRestoreRelative p f (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖))
    (hg : ∀ a, Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
      ‖jetRestoreRelative p g (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖))
    (hd : ∀ a, Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
      ‖jetRestoreRelative p d (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖))
    (hpair : ∀ (α : Fin (n + 2) → Fin 4), Even (n + 2) ∧ InfraredBalancedLabels α → ∀ b : ℂ,
      (∑ m : Fin (n + 2) → JetMultiIndex, ∑' z : RGAnchoredPositionTuple (n + 1),
        f (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ i (α i)) m b z.val) =
      (∑ m : Fin (n + 2) → JetMultiIndex, ∑' z : RGAnchoredPositionTuple (n + 1),
        g (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ i (α i)) m b z.val) -
      (∑ m : Fin (n + 2) → JetMultiIndex, ∑' z : RGAnchoredPositionTuple (n + 1),
        d (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ i (α i)) m b z.val)) :
    jetCoefficientLowForm (jetRestoreRelative p f) n φ =
      jetCoefficientLowForm (jetRestoreRelative p g) n φ - jetCoefficientLowForm (jetRestoreRelative p d) n φ := by
  rw [jetCoefficientLowForm_restore_eq_anchor_labels p f n φ hf,
    jetCoefficientLowForm_restore_eq_anchor_labels p g n φ hg,
    jetCoefficientLowForm_restore_eq_anchor_labels p d n φ hd,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  by_cases ha : Even (n + 2) ∧ InfraredBalancedLabels α
  · rw [if_pos ha, if_pos ha, if_pos ha,
      ← (jetRestoreRelative_label_trace_summable p g n φ α ha hg).tsum_sub
        (jetRestoreRelative_label_trace_summable p d n φ α ha hd)]
    apply tsum_congr
    intro b
    rw [hpair α ha, mul_sub]
  · simp only [if_neg ha, sub_zero]

/-- The anchorwise subtraction of ordered rows transfers through the
complete exterior projection, retaining both source factorials. -/
theorem JetKernel.ofRelative_lowForm_sub_of_anchor_pairings
    (p : Fin 2 → ℝ × ℝ)
    (f g d : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (hf : ∀ a, Summable (fun z : RGAnchoredPositionTuple (n + 1) => ‖f (n + 1) a z‖))
    (hg : ∀ a, Summable (fun z : RGAnchoredPositionTuple (n + 1) => ‖g (n + 1) a z‖))
    (hd : ∀ a, Summable (fun z : RGAnchoredPositionTuple (n + 1) => ‖d (n + 1) a z‖))
    (hpair : ∀ (π : Equiv.Perm (Fin (n + 2))) (α : Fin (n + 2) → Fin 4),
      Even (n + 2) ∧ InfraredBalancedLabels α → ∀ b : ℂ,
      (∑ m, ∑' z : RGAnchoredPositionTuple (n + 1),
        f (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ (π i) (α i)) m b z.val) =
      (∑ m, ∑' z : RGAnchoredPositionTuple (n + 1),
        g (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ (π i) (α i)) m b z.val) -
      (∑ m, ∑' z : RGAnchoredPositionTuple (n + 1),
        d (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ (π i) (α i)) m b z.val)) :
    (JetKernel.ofRelative p f).lowForm n φ =
      (JetKernel.ofRelative p g).lowForm n φ - (JetKernel.ofRelative p d).lowForm n φ := by
  rw [JetKernel.ofRelative_lowForm_eq_exterior_average p f n φ hφ hf,
    JetKernel.ofRelative_lowForm_eq_exterior_average p g n φ hφ hg,
    JetKernel.ofRelative_lowForm_eq_exterior_average p d n φ hφ hd,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [jetCoefficientLowForm_restore_sub_of_anchor_pairings p f g d n (fun i => φ (π i))
    (jetRestoreRelative_permuted_tests_summable_norm p f n φ hφ hf π)
    (jetRestoreRelative_permuted_tests_summable_norm p g n φ hφ hg π)
    (jetRestoreRelative_permuted_tests_summable_norm p d n φ hφ hd π) (hpair π)]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetRestoreRelative_label_trace_summable`

```lean
theorem jetRestoreRelative_label_trace_summable
 (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2))
 (α : Fin (n + 2) → Fin 4) (ha: Even (n + 2) ∧ InfraredBalancedLabels α)
 (hf: ∀ a: Fin (n + 2) → JetLeg,
 Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 ‖jetRestoreRelative p f (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖)):
 Summable (fun b: ℤ × ℤ =>
 renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
 ∑ m: Fin (n + 2) → JetMultiIndex, ∑' z: RGAnchoredPositionTuple (n + 1),
 f (n + 1) (fun i => (α i, m i)) z *
 jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetCoefficientLowForm_restore_sub_of_anchor_pairings`

```lean
theorem jetCoefficientLowForm_restore_sub_of_anchor_pairings
 (p: Fin 2 → ℝ × ℝ)
 (f g d: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2))
 (hf: ∀ a, Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 ‖jetRestoreRelative p f (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖))
 (hg: ∀ a, Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 ‖jetRestoreRelative p g (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖))
 (hd: ∀ a, Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 ‖jetRestoreRelative p d (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖))
 (hpair: ∀ (α : Fin (n + 2) → Fin 4), Even (n + 2) ∧ InfraredBalancedLabels α → ∀ b: ℂ,
 (∑ m: Fin (n + 2) → JetMultiIndex, ∑' z: RGAnchoredPositionTuple (n + 1),
 f (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ i (α i)) m b z.val) =
 (∑ m: Fin (n + 2) → JetMultiIndex, ∑' z: RGAnchoredPositionTuple (n + 1),
 g (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ i (α i)) m b z.val) -
 (∑ m: Fin (n + 2) → JetMultiIndex, ∑' z: RGAnchoredPositionTuple (n + 1),
 d (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ i (α i)) m b z.val)):
 jetCoefficientLowForm (jetRestoreRelative p f) n φ =
 jetCoefficientLowForm (jetRestoreRelative p g) n φ - jetCoefficientLowForm (jetRestoreRelative p d) n φ
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.ofRelative_lowForm_sub_of_anchor_pairings`

```lean
theorem JetKernel.ofRelative_lowForm_sub_of_anchor_pairings
 (p: Fin 2 → ℝ × ℝ)
 (f g d: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
 (hf: ∀ a, Summable (fun z: RGAnchoredPositionTuple (n + 1) => ‖f (n + 1) a z‖))
 (hg: ∀ a, Summable (fun z: RGAnchoredPositionTuple (n + 1) => ‖g (n + 1) a z‖))
 (hd: ∀ a, Summable (fun z: RGAnchoredPositionTuple (n + 1) => ‖d (n + 1) a z‖))
 (hpair: ∀ (π : Equiv.Perm (Fin (n + 2))) (α : Fin (n + 2) → Fin 4),
 Even (n + 2) ∧ InfraredBalancedLabels α → ∀ b: ℂ,
 (∑ m, ∑' z: RGAnchoredPositionTuple (n + 1),
 f (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ (π i) (α i)) m b z.val) =
 (∑ m, ∑' z: RGAnchoredPositionTuple (n + 1),
 g (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ (π i) (α i)) m b z.val) -
 (∑ m, ∑' z: RGAnchoredPositionTuple (n + 1),
 d (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ (π i) (α i)) m b z.val)):
 (JetKernel.ofRelative p f).lowForm n φ =
 (JetKernel.ofRelative p g).lowForm n φ - (JetKernel.ofRelative p d).lowForm n φ
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
