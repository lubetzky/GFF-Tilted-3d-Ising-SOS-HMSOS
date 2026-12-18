-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeInitialSelection
import Mathlib.Tactic

/-!
# Initial-leaf subfamilies and occurrence marks

Selecting one initial occurrence injects the family of trees with
at least one initial leaf into the occurrence-marked family. The kernel
identity is signed; positive norm summation is applied only afterwards.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A reduced tree contains an initial endpoint precisely when an
initial endpoint occurs in one of its irrelevant children. Local leaves
at the current scale do not count as initial endpoints. -/
@[expose] def JetKernelTreeHasInitial {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (I₀ : Type) :
    (h : ℕ) → JetKernelTreePositiveIndex G I₀ h → Prop
  | 0, _ => True
  | h + 1, Sum.inl t => JetKernelTreeHasInitial G I₀ h t
  | h + 1, Sum.inr (Sum.inl t) => JetKernelTreeHasInitial G I₀ h t.2
  | h + 1, Sum.inr (Sum.inr t) =>
      ∃ j u, t.2.2 j = Sum.inr u ∧ JetKernelTreeHasInitial G I₀ h u

set_option backward.isDefEq.respectTransparency false in
/-- Every initial-containing reduced tree has an occurrence marking.
No norm, convergence, flavor decoration or tree estimate is assumed. -/
theorem jetKernelTreeHasInitial_exists_mark
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (I₀ : Type) :
    ∀ h t, JetKernelTreeHasInitial G I₀ h t →
      ∃ m, jetKernelTreeInitialMarkForget G I₀ h m = t := by
  intro h
  induction h with
  | zero => intro t _; exact ⟨t, rfl⟩
  | succ h ih =>
    rintro (t | (t | t)) ht
    · obtain ⟨m, hm⟩ := ih t ht
      refine ⟨Sum.inl m, ?_⟩
      change Sum.inl (jetKernelTreeInitialMarkForget G I₀ h m) = Sum.inl t
      rw [hm]
    · obtain ⟨m, hm⟩ := ih t.2 ht
      refine ⟨Sum.inr (Sum.inl (t.1, m)), ?_⟩
      simp only [jetKernelTreeInitialMarkForget]
      rw [hm]
    · obtain ⟨j, u, hju, hu⟩ := ht
      obtain ⟨m, hm⟩ := ih u hu
      let v : (l : Fin (t.1 + 2)) →
          JetKernelTreeMarkedSlotIndex
            (JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G I₀ h)
            (JetKernelTreeMarkedIndex G
              (fun h => JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G I₀ h) I₀ 0 h)
            j l := fun l =>
        if hl : l = j then cast (by simp [JetKernelTreeMarkedSlotIndex, hl]) m
        else cast (by simp [JetKernelTreeMarkedSlotIndex, hl]) (t.2.2 l)
      refine ⟨Sum.inr (Sum.inr ⟨t.1, j, t.2.1, v⟩), ?_⟩
      dsimp only [jetKernelTreeInitialMarkForget]
      congr 3
      apply Prod.ext
      · rfl
      funext l
      dsimp only [jetKernelTreeMarkedSlotForget, v]
      split_ifs with hl
      · subst l
        simpa only [cast_cast, cast_eq, hm] using hju.symm
      · simp only [cast_cast, cast_eq]

/-- Selecting one occurrence gives a bound on the positive norm sum
of the actual initial-containing subfamily, without multiplicity. -/
theorem jetKernelTreeInitialSubfamily_sum_normAt_le_marked
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) {I₀ : Type} (K₀ : I₀ → JetKernel p)
    (h : ℕ) (κ ρ s : ℝ) :
    (∑' t : {t : JetKernelTreePositiveIndex G I₀ h // JetKernelTreeHasInitial G I₀ h t},
      (jetKernelTreePositiveFamily G D H K₀ h t.val).normAt κ ρ s) ≤
    ∑' m, (jetKernelTreeInitialMarkedFamily G D H K₀ h m).normAt κ ρ s := by
  let f := fun t : {t : JetKernelTreePositiveIndex G I₀ h // JetKernelTreeHasInitial G I₀ h t} =>
    (jetKernelTreeHasInitial_exists_mark G I₀ h t.val t.property).choose
  have hf (t : {t : JetKernelTreePositiveIndex G I₀ h // JetKernelTreeHasInitial G I₀ h t}) :
      jetKernelTreeInitialMarkForget G I₀ h (f t) = t.val :=
    (jetKernelTreeHasInitial_exists_mark G I₀ h t.val t.property).choose_spec
  have hi : Function.Injective f := by
    intro t u htu
    apply Subtype.ext
    rw [← hf t, ← hf u, htu]
  have hk t : jetKernelTreeInitialMarkedFamily G D H K₀ h (f t) =
      jetKernelTreePositiveFamily G D H K₀ h t.val := by
    rw [jetKernelTreeInitialMarkForget_kernel, hf t]
  simpa only [hk] using ENNReal.tsum_comp_le_tsum_of_injective hi
    (fun m => (jetKernelTreeInitialMarkedFamily G D H K₀ h m).normAt κ ρ s)

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelTreeHasInitial_exists_mark`

```lean
theorem jetKernelTreeHasInitial_exists_mark
 {p: Fin 2 → ℝ × ℝ} (G: JetKernelIntegration p) (I₀ : Type):
 ∀ h t, JetKernelTreeHasInitial G I₀ h t →
 ∃ m, jetKernelTreeInitialMarkForget G I₀ h m = t
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetKernelTreeInitialSubfamily_sum_normAt_le_marked`

```lean
theorem jetKernelTreeInitialSubfamily_sum_normAt_le_marked
 {p: Fin 2 → ℝ × ℝ} (G: JetKernelIntegration p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) {I₀ : Type} (K₀ : I₀ → JetKernel p)
 (h: ℕ) (κ ρ s: ℝ):
 (∑' t: {t: JetKernelTreePositiveIndex G I₀ h // JetKernelTreeHasInitial G I₀ h t},
 (jetKernelTreePositiveFamily G D H K₀ h t.val).normAt κ ρ s) ≤
 ∑' m, (jetKernelTreeInitialMarkedFamily G D H K₀ h m).normAt κ ρ s
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
