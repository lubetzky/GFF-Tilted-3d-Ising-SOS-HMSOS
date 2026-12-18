-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOrderedRestoration
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Absolute ordered forms after permuting the test occurrences
 One original occurrence supplies the
summable anchor; an exterior permutation moves that occurrence but
does not introduce a new summability assumption on the other fields.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- An arbitrary exterior permutation of the tests preserves absolute
convergence of each actual ordered restored coefficient pairing. -/
theorem jetRestoreRelative_permuted_tests_summable_norm
    (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (hf : ∀ a : Fin (n + 2) → JetLeg,
      Summable (fun z : RGAnchoredPositionTuple (n + 1) => ‖f (n + 1) a z‖))
    (π : Equiv.Perm (Fin (n + 2))) (a : Fin (n + 2) → JetLeg) :
    Summable (fun x : Fin (n + 2) → ℤ × ℤ =>
      ‖jetRestoreRelative p f (n + 2) a x *
        ∏ i, JetLowFamily.jetValue (fun j => φ (π j)) i (a i) (x i)‖) := by
  let a' := a ∘ π.symm
  have hs := jetRestoreRelative_permuted_low_summable p f n φ hφ π a' (hf (a' ∘ π))
  have hs' := (summable_norm_iff.mpr hs).comp_injective
    (jetOccurrencePermute (A := ℤ × ℤ) π.symm).injective
  have ha : a' ∘ π = a := by funext i; simp [a']
  have hx (x : Fin (n + 2) → ℤ × ℤ) : (x ∘ π.symm) ∘ π = x := by funext i; simp
  apply hs'.congr
  intro x
  change ‖jetRestoreRelative p f (n + 2) (a' ∘ π) ((x ∘ π.symm) ∘ π) *
      ∏ i, φ.jetValue i (a' i) ((x ∘ π.symm) i)‖ = _
  rw [ha, hx]
  congr 1
  congr 1
  have hp := Equiv.prod_comp π (fun i => φ.jetValue i (a (π.symm i)) (x (π.symm i)))
  change (∏ i, φ.jetValue i (a (π.symm i)) (x (π.symm i))) =
    ∏ i, φ.jetValue (π i) (a i) (x i)
  simpa only [π.symm_apply_apply] using hp.symm

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

### `jetRestoreRelative_permuted_tests_summable_norm`

```lean
theorem jetRestoreRelative_permuted_tests_summable_norm
 (p: Fin 2 → ℝ × ℝ)
 (f: (n: ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
 {R: ℝ} (n: ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
 (hf: ∀ a: Fin (n + 2) → JetLeg,
 Summable (fun z: RGAnchoredPositionTuple (n + 1) => ‖f (n + 1) a z‖))
 (π : Equiv.Perm (Fin (n + 2))) (a: Fin (n + 2) → JetLeg):
 Summable (fun x: Fin (n + 2) → ℤ × ℤ =>
 ‖jetRestoreRelative p f (n + 2) a x *
 ∏ i, JetLowFamily.jetValue (fun j => φ (π j)) i (a i) (x i)‖)
```

Quantifiers: every displayed binder, in its displayed order; section variables
used by the declaration have the types declared in the module above.
Hypotheses: each displayed named premise retains its literal type. Finiteness,
positivity, shell data, exact-chart and convergence premises are not implicit
source assumptions; source-facing choices discharge them where required.
Conclusion: the entire proposition or definition type after the final binder.
-/
