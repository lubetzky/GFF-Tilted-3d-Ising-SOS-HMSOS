-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOrderedAnchorPairing
public import TiltedIsing.Impl.RG.JetKernelTranslatedJetProduct
public import TiltedIsing.Impl.RG.JetKernelWordMass
import Mathlib.Tactic

/-! # Anchor and field-label assembly of ordered forms
 The anchor character depends on field
labels alone. Hence the finite derivative-word sum belongs inside the
freely summed anchor, with all convergence inherited from the full form.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Translate a complete low-family jet product into the free-anchor
and relative coordinates, retaining every field occurrence. -/
theorem jetLowFamily_product_eq_translated {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R (n + 1)) (α : Fin (n + 1) → Fin 4)
    (m : Fin (n + 1) → JetMultiIndex) (b : ℤ × ℤ) (z : RGAnchoredPositionTuple n) :
    (∏ i, φ.jetValue i (α i, m i) (z.val i + b)) =
      jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val := by
  simp only [JetLowFamily.jetValue, jetTranslatedJetProduct]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  apply Complex.ext <;> simp [Prod.fst_add, Prod.snd_add, Int.cast_add, add_comm]

/-- The exact anchor/label formula for an absolutely convergent ordered
restored form. It applies even when the summable test is not first. -/
theorem jetCoefficientLowForm_restore_eq_anchor_labels
    (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2))
    (hf : ∀ a : Fin (n + 2) → JetLeg,
      Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
        ‖jetRestoreRelative p f (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖)) :
    jetCoefficientLowForm (jetRestoreRelative p f) n φ =
      (Nat.factorial (n + 2) : ℂ)⁻¹ * ∑ α : Fin (n + 2) → Fin 4,
        if Even (n + 2) ∧ InfraredBalancedLabels α then
          ∑' b : ℤ × ℤ,
            renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
              ∑ m : Fin (n + 2) → JetMultiIndex, ∑' z : RGAnchoredPositionTuple (n + 1),
                f (n + 1) (fun i => (α i, m i)) z *
                  jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val
        else 0 := by
  unfold jetCoefficientLowForm
  congr 1
  rw [← (jetWordSplitEquiv (n + 2)).symm.sum_comp
    (fun a : Fin (n + 2) → JetLeg => ∑' x : Fin (n + 2) → ℤ × ℤ,
      jetRestoreRelative p f (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i))]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro α _
  by_cases ha : Even (n + 2) ∧ InfraredBalancedLabels α
  · rw [if_pos ha]
    let T := fun (m : Fin (n + 2) → JetMultiIndex) (b : ℤ × ℤ) =>
      renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
        ∑' z : RGAnchoredPositionTuple (n + 1), f (n + 1) (fun i => (α i, m i)) z *
          jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val
    have htrace (m : Fin (n + 2) → JetMultiIndex) :
        ((∑' x : Fin (n + 2) → ℤ × ℤ,
          jetRestoreRelative p f (n + 2) (fun i => (α i, m i)) x *
            ∏ i, φ.jetValue i (α i, m i) (x i)) = ∑' b : ℤ × ℤ, T m b) ∧ Summable (T m) := by
      have hh := jetRestoreRelative_pairing_eq_anchor_of_summable p f (n + 1)
        (fun i => (α i, m i)) ⟨by omega, ha.1, ha.2⟩
        (fun x => ∏ i, φ.jetValue i (α i, m i) (x i)) (hf (fun i => (α i, m i)))
      simpa only [T, jetLowFamily_product_eq_translated,
        show jetWordMomentum p (fun i => (α i, m i)) =
          jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)) from rfl] using hh
    calc
      _ = ∑ m : Fin (n + 2) → JetMultiIndex, ∑' b : ℤ × ℤ, T m b := by
        apply Finset.sum_congr rfl
        intro m _
        exact (htrace m).1
      _ = ∑' b : ℤ × ℤ, ∑ m : Fin (n + 2) → JetMultiIndex, T m b :=
        (Summable.tsum_finsetSum (fun m _ => (htrace m).2)).symm
      _ = _ := by
        apply tsum_congr
        intro b
        simp only [T, Finset.mul_sum]
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro m _
    have hs : ¬ (2 ≤ n + 2 ∧ Even (n + 2) ∧
        InfraredBalancedLabels (fun i => ((α i, m i) : JetLeg).1)) := fun h => ha h.2
    change (∑' x : Fin (n + 2) → ℤ × ℤ,
      jetRestoreRelative p f (n + 2) (fun i => (α i, m i)) x * ∏ i, φ.jetValue i (α i, m i) (x i)) = 0
    simp only [jetRestoreRelative, if_neg hs, zero_mul, tsum_zero]

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetLowFamily_product_eq_translated`

```lean
theorem jetLowFamily_product_eq_translated {R: ℝ} {n: ℕ}
 (φ : JetLowFamily R (n + 1)) (α : Fin (n + 1) → Fin 4)
 (m: Fin (n + 1) → JetMultiIndex) (b: ℤ × ℤ) (z: RGAnchoredPositionTuple n):
 (∏ i, φ.jetValue i (α i, m i) (z.val i + b)) =
 jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetCoefficientLowForm_restore_eq_anchor_labels`

```lean
theorem jetCoefficientLowForm_restore_eq_anchor_labels
 (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2))
 (hf: ∀ a: Fin (n + 2) → JetLeg,
 Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 ‖jetRestoreRelative p f (n + 2) a x * ∏ i, φ.jetValue i (a i) (x i)‖)):
 jetCoefficientLowForm (jetRestoreRelative p f) n φ =
 (Nat.factorial (n + 2): ℂ)⁻¹ * ∑ α : Fin (n + 2) → Fin 4,
 if Even (n + 2) ∧ InfraredBalancedLabels α then
 ∑' b: ℤ × ℤ,
 renormalizedLatticeCharacter (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero))) b *
 ∑ m: Fin (n + 2) → JetMultiIndex, ∑' z: RGAnchoredPositionTuple (n + 1),
 f (n + 1) (fun i => (α i, m i)) z *
 jetTranslatedJetProduct (fun i => φ i (α i)) m (⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) z.val
 else 0
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
