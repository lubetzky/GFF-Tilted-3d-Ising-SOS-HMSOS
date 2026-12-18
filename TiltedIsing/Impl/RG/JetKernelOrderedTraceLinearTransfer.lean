-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOrderedLabelLinearTransfer
import Mathlib.Tactic

/-! # Transfer after unpinned summation by parts

A convergent identity for the complete anchor
trace passes through the finite label sum and exterior average.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Anchor-trace ordered subtraction transfers to the actual ordered
full forms, with its precise factorial normalization. -/
theorem jetCoefficientLowForm_restore_sub_of_anchor_traces
    (p : Fin 2 → ℝ × ℝ)
    (f g d : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2))
    (hf : ∀ a, Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
      ‖jetRestoreRelative p f (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖))
    (hg : ∀ a, Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
      ‖jetRestoreRelative p g (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖))
    (hd : ∀ a, Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
      ‖jetRestoreRelative p d (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖))
    (htrace : ∀ (α : Fin (n + 2) → Fin 4), Even (n + 2) ∧ InfraredBalancedLabels α →
      (∑' b : ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
        ∑ m : Fin (n + 2) → JetMultiIndex, ∑' z : RGAnchoredPositionTuple (n + 1),
          f (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val) =
      (∑' b : ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
        ∑ m : Fin (n + 2) → JetMultiIndex, ∑' z : RGAnchoredPositionTuple (n + 1),
          g (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val) -
      (∑' b : ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
        ∑ m : Fin (n + 2) → JetMultiIndex, ∑' z : RGAnchoredPositionTuple (n + 1),
          d (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val)) :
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
  · simpa only [if_pos ha] using htrace α ha
  · simp only [if_neg ha, sub_zero]

/-- The anchor-trace subtraction of ordered rows transfers through the
complete exterior projection, retaining both source factorials. -/
theorem JetKernel.ofRelative_lowForm_sub_of_anchor_traces
    (p : Fin 2 → ℝ × ℝ)
    (f g d : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (hf : ∀ a, Summable (fun z : RGAnchoredPositionTuple (n + 1) => ‖f (n + 1) a z‖))
    (hg : ∀ a, Summable (fun z : RGAnchoredPositionTuple (n + 1) => ‖g (n + 1) a z‖))
    (hd : ∀ a, Summable (fun z : RGAnchoredPositionTuple (n + 1) => ‖d (n + 1) a z‖))
    (htrace : ∀ (π : Equiv.Perm (Fin (n + 2))) (α : Fin (n + 2) → Fin 4), Even (n + 2) ∧ InfraredBalancedLabels α →
      (∑' b : ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
        ∑ m : Fin (n + 2) → JetMultiIndex, ∑' z : RGAnchoredPositionTuple (n + 1),
          f (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ (π i) (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val) =
      (∑' b : ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
        ∑ m : Fin (n + 2) → JetMultiIndex, ∑' z : RGAnchoredPositionTuple (n + 1),
          g (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ (π i) (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val) -
      (∑' b : ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
        ∑ m : Fin (n + 2) → JetMultiIndex, ∑' z : RGAnchoredPositionTuple (n + 1),
          d (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ (π i) (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val)) :
    (JetKernel.ofRelative p f).lowForm n φ =
      (JetKernel.ofRelative p g).lowForm n φ - (JetKernel.ofRelative p d).lowForm n φ := by
  rw [JetKernel.ofRelative_lowForm_eq_exterior_average p f n φ hφ hf,
    JetKernel.ofRelative_lowForm_eq_exterior_average p g n φ hφ hg,
    JetKernel.ofRelative_lowForm_eq_exterior_average p d n φ hφ hd,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [jetCoefficientLowForm_restore_sub_of_anchor_traces p f g d n (fun i => φ (π i))
    (jetRestoreRelative_permuted_tests_summable_norm p f n φ hφ hf π)
    (jetRestoreRelative_permuted_tests_summable_norm p g n φ hφ hg π)
    (jetRestoreRelative_permuted_tests_summable_norm p d n φ hφ hd π) (htrace π)]
  ring

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetCoefficientLowForm_restore_sub_of_anchor_traces`

```lean
theorem jetCoefficientLowForm_restore_sub_of_anchor_traces
 (p: Fin 2 → ℝ × ℝ)
 (f g d: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2))
 (hf: ∀ a, Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 ‖jetRestoreRelative p f (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖))
 (hg: ∀ a, Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 ‖jetRestoreRelative p g (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖))
 (hd: ∀ a, Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 ‖jetRestoreRelative p d (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖))
 (htrace: ∀ (α : Fin (n + 2) → Fin 4), Even (n + 2) ∧ InfraredBalancedLabels α →
 (∑' b: ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
 ∑ m: Fin (n + 2) → JetMultiIndex, ∑' z: RGAnchoredPositionTuple (n + 1),
 f (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val) =
 (∑' b: ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
 ∑ m: Fin (n + 2) → JetMultiIndex, ∑' z: RGAnchoredPositionTuple (n + 1),
 g (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val) -
 (∑' b: ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
 ∑ m: Fin (n + 2) → JetMultiIndex, ∑' z: RGAnchoredPositionTuple (n + 1),
 d (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val)):
 jetCoefficientLowForm (jetRestoreRelative p f) n φ =
 jetCoefficientLowForm (jetRestoreRelative p g) n φ - jetCoefficientLowForm (jetRestoreRelative p d) n φ
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `JetKernel.ofRelative_lowForm_sub_of_anchor_traces`

```lean
theorem JetKernel.ofRelative_lowForm_sub_of_anchor_traces
 (p: Fin 2 → ℝ × ℝ)
 (f g d: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
 (hf: ∀ a, Summable (fun z: RGAnchoredPositionTuple (n + 1) => ‖f (n + 1) a z‖))
 (hg: ∀ a, Summable (fun z: RGAnchoredPositionTuple (n + 1) => ‖g (n + 1) a z‖))
 (hd: ∀ a, Summable (fun z: RGAnchoredPositionTuple (n + 1) => ‖d (n + 1) a z‖))
 (htrace: ∀ (π : Equiv.Perm (Fin (n + 2))) (α : Fin (n + 2) → Fin 4), Even (n + 2) ∧ InfraredBalancedLabels α →
 (∑' b: ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
 ∑ m: Fin (n + 2) → JetMultiIndex, ∑' z: RGAnchoredPositionTuple (n + 1),
 f (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ (π i) (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val) =
 (∑' b: ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
 ∑ m: Fin (n + 2) → JetMultiIndex, ∑' z: RGAnchoredPositionTuple (n + 1),
 g (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ (π i) (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val) -
 (∑' b: ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
 ∑ m: Fin (n + 2) → JetMultiIndex, ∑' z: RGAnchoredPositionTuple (n + 1),
 d (n + 1) (fun i => (α i, m i)) z * jetTranslatedJetProduct (fun i => φ (π i) (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val)):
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
