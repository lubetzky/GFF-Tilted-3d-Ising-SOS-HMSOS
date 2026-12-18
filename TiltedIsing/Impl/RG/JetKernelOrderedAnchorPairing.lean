-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOrderedRestoration
import Mathlib.Tactic

/-! # Anchor pairing of absolutely convergent ordered forms
 This version permits the summable test
occurrence to be anywhere in the word, as happens after exterior
projection. The exact full absolute sum supplies all Fubini hypotheses.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Covariance restores the freely summed anchor in any absolutely
convergent ordered pairing, with no distinguished test occurrence. -/
theorem jetCoefficient_pairing_eq_relative_of_summable
    (n : ℕ) (f Φ : (Fin (n + 1) → ℤ × ℤ) → ℂ) (P : ℝ × ℝ)
    (htranslate : ∀ x z, f (fun i => x i + z) = f x * renormalizedLatticeCharacter P z)
    (hs : Summable (fun x => ‖f x * Φ x‖)) :
    (∑' x, f x * Φ x) = ∑' z : RGAnchoredPositionTuple n,
      f z.val * ∑' b : ℤ × ℤ,
        renormalizedLatticeCharacter P b * Φ (fun i => z.val i + b) := by
  let H := fun az : (ℤ × ℤ) × RGAnchoredPositionTuple n =>
    f (fun i => az.2.val i + az.1) * Φ (fun i => az.2.val i + az.1)
  have hH : Summable H := hs.of_norm.comp_injective (jetPositionAnchorEquiv n).symm.injective
  have he : (∑' x, f x * Φ x) = ∑' az, H az := by
    rw [← (jetPositionAnchorEquiv n).tsum_eq H]
    apply tsum_congr
    intro x
    change f x * Φ x = f (fun i => x i - x 0 + x 0) * Φ (fun i => x i - x 0 + x 0)
    simp only [sub_add_cancel]
  rw [he, hH.tsum_prod, ← hH.tsum_comm]
  congr 1
  funext z
  rw [← tsum_mul_left]
  apply tsum_congr
  intro b
  dsimp only [H]
  rw [htranslate]
  ring

/-- Restored relative rows have their literal pinned coefficients on
supported words; no averaging or factorial has yet been introduced. -/
theorem jetRestoreRelative_at_anchor
    (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n)
    (ha : 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (a i).1)) :
    jetRestoreRelative p f (n + 1) a z.val = f n a z := by
  simp only [jetRestoreRelative, if_pos ha]
  have hz : (⟨fun i => z.val i - z.val 0, by ext <;> simp⟩ : RGAnchoredPositionTuple n) = z := by
    apply Subtype.ext
    funext i
    change z.val i - z.val 0 = z.val i
    rw [z.property]
    exact sub_zero _
  rw [hz, z.property]
  simp [renormalizedLatticeCharacter, sourceMomentumDot, rgIntegerDisplacement]

/-- The ordered full pairing of a supported restored row is its actual
relative Taylor row times the complete anchor character. -/
theorem jetRestoreRelative_pairing_eq_relative_of_summable
    (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg)
    (ha : 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (a i).1))
    (Φ : (Fin (n + 1) → ℤ × ℤ) → ℂ)
    (hs : Summable (fun x => ‖jetRestoreRelative p f (n + 1) a x * Φ x‖)) :
    (∑' x, jetRestoreRelative p f (n + 1) a x * Φ x) =
      ∑' z : RGAnchoredPositionTuple n, f n a z * ∑' b : ℤ × ℤ,
        renormalizedLatticeCharacter (jetWordMomentum p a) b * Φ (fun i => z.val i + b) := by
  rw [jetCoefficient_pairing_eq_relative_of_summable n _ Φ _
    (jetRestoreRelative_translate p f (n + 1) a) hs]
  simp only [jetRestoreRelative_at_anchor p f n a _ ha]

/-- Anchor-first Fubini, together with the summability of its actual
anchor trace, for any absolutely convergent ordered pairing. -/
theorem jetCoefficient_pairing_eq_anchor_of_summable
    (n : ℕ) (f Φ : (Fin (n + 1) → ℤ × ℤ) → ℂ) (P : ℝ × ℝ)
    (htranslate : ∀ x z, f (fun i => x i + z) = f x * renormalizedLatticeCharacter P z)
    (hs : Summable (fun x => ‖f x * Φ x‖)) :
    ((∑' x, f x * Φ x) = ∑' b : ℤ × ℤ, renormalizedLatticeCharacter P b *
      ∑' z : RGAnchoredPositionTuple n, f z.val * Φ (fun i => z.val i + b)) ∧
    Summable (fun b : ℤ × ℤ => renormalizedLatticeCharacter P b *
      ∑' z : RGAnchoredPositionTuple n, f z.val * Φ (fun i => z.val i + b)) := by
  let H := fun az : (ℤ × ℤ) × RGAnchoredPositionTuple n =>
    f (fun i => az.2.val i + az.1) * Φ (fun i => az.2.val i + az.1)
  have hH : Summable H := hs.of_norm.comp_injective (jetPositionAnchorEquiv n).symm.injective
  have he : (∑' x, f x * Φ x) = ∑' az, H az := by
    rw [← (jetPositionAnchorEquiv n).tsum_eq H]
    apply tsum_congr
    intro x
    change f x * Φ x = f (fun i => x i - x 0 + x 0) * Φ (fun i => x i - x 0 + x 0)
    simp only [sub_add_cancel]
  have hb (b : ℤ × ℤ) : (∑' z : RGAnchoredPositionTuple n, H (b, z)) =
      renormalizedLatticeCharacter P b * ∑' z : RGAnchoredPositionTuple n,
        f z.val * Φ (fun i => z.val i + b) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro z
    dsimp only [H]
    rw [htranslate]
    ring
  constructor
  · rw [he, hH.tsum_prod]
    exact tsum_congr hb
  · exact hH.prod.congr hb

/-- Anchor-first pairing and trace convergence for a supported restored
row. This is the form used after summing the finite derivative labels. -/
theorem jetRestoreRelative_pairing_eq_anchor_of_summable
    (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg)
    (ha : 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (a i).1))
    (Φ : (Fin (n + 1) → ℤ × ℤ) → ℂ)
    (hs : Summable (fun x => ‖jetRestoreRelative p f (n + 1) a x * Φ x‖)) :
    ((∑' x, jetRestoreRelative p f (n + 1) a x * Φ x) =
      ∑' b : ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p a) b *
        ∑' z : RGAnchoredPositionTuple n, f n a z * Φ (fun i => z.val i + b)) ∧
    Summable (fun b : ℤ × ℤ => renormalizedLatticeCharacter (jetWordMomentum p a) b *
      ∑' z : RGAnchoredPositionTuple n, f n a z * Φ (fun i => z.val i + b)) := by
  have hh := jetCoefficient_pairing_eq_anchor_of_summable n _ Φ _
    (jetRestoreRelative_translate p f (n + 1) a) hs
  simpa only [jetRestoreRelative_at_anchor p f n a _ ha] using hh

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetCoefficient_pairing_eq_relative_of_summable`

```lean
theorem jetCoefficient_pairing_eq_relative_of_summable
 (n: ℕ) (f Φ : (Fin (n + 1) → ℤ × ℤ) → ℂ) (P: ℝ × ℝ)
 (htranslate: ∀ x z, f (fun i => x i + z) = f x * renormalizedLatticeCharacter P z)
 (hs: Summable (fun x => ‖f x * Φ x‖)):
 (∑' x, f x * Φ x) = ∑' z: RGAnchoredPositionTuple n,
 f z.val * ∑' b: ℤ × ℤ,
 renormalizedLatticeCharacter P b * Φ (fun i => z.val i + b)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetRestoreRelative_at_anchor`

```lean
theorem jetRestoreRelative_at_anchor
 (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 (n: ℕ) (a: Fin (n + 1) → JetLeg) (z: RGAnchoredPositionTuple n)
 (ha: 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (a i).1)):
 jetRestoreRelative p f (n + 1) a z.val = f n a z
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetRestoreRelative_pairing_eq_relative_of_summable`

```lean
theorem jetRestoreRelative_pairing_eq_relative_of_summable
 (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 (n: ℕ) (a: Fin (n + 1) → JetLeg)
 (ha: 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (a i).1))
 (Φ : (Fin (n + 1) → ℤ × ℤ) → ℂ)
 (hs: Summable (fun x => ‖jetRestoreRelative p f (n + 1) a x * Φ x‖)):
 (∑' x, jetRestoreRelative p f (n + 1) a x * Φ x) =
 ∑' z: RGAnchoredPositionTuple n, f n a z * ∑' b: ℤ × ℤ,
 renormalizedLatticeCharacter (jetWordMomentum p a) b * Φ (fun i => z.val i + b)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetCoefficient_pairing_eq_anchor_of_summable`

```lean
theorem jetCoefficient_pairing_eq_anchor_of_summable
 (n: ℕ) (f Φ : (Fin (n + 1) → ℤ × ℤ) → ℂ) (P: ℝ × ℝ)
 (htranslate: ∀ x z, f (fun i => x i + z) = f x * renormalizedLatticeCharacter P z)
 (hs: Summable (fun x => ‖f x * Φ x‖)):
 ((∑' x, f x * Φ x) = ∑' b: ℤ × ℤ, renormalizedLatticeCharacter P b *
 ∑' z: RGAnchoredPositionTuple n, f z.val * Φ (fun i => z.val i + b)) ∧
 Summable (fun b: ℤ × ℤ => renormalizedLatticeCharacter P b *
 ∑' z: RGAnchoredPositionTuple n, f z.val * Φ (fun i => z.val i + b))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.

### `jetRestoreRelative_pairing_eq_anchor_of_summable`

```lean
theorem jetRestoreRelative_pairing_eq_anchor_of_summable
 (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 (n: ℕ) (a: Fin (n + 1) → JetLeg)
 (ha: 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (a i).1))
 (Φ : (Fin (n + 1) → ℤ × ℤ) → ℂ)
 (hs: Summable (fun x => ‖jetRestoreRelative p f (n + 1) a x * Φ x‖)):
 ((∑' x, jetRestoreRelative p f (n + 1) a x * Φ x) =
 ∑' b: ℤ × ℤ, renormalizedLatticeCharacter (jetWordMomentum p a) b *
 ∑' z: RGAnchoredPositionTuple n, f n a z * Φ (fun i => z.val i + b)) ∧
 Summable (fun b: ℤ × ℤ => renormalizedLatticeCharacter (jetWordMomentum p a) b *
 ∑' z: RGAnchoredPositionTuple n, f n a z * Φ (fun i => z.val i + b))
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
