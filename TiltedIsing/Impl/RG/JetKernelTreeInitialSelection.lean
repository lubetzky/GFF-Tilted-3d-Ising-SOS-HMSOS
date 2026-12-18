-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeInitialMarks
import Mathlib.Tactic

/-!
# Forgetting a distinguished initial occurrence

The initial-leaf estimate counts occurrences before signs. Forgetting
that occurrence gives the original reduced tree and exactly its signed
kernel, including its normalization and all grouped flavor words.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Forgetting a marked slot retains its unmarked sibling choices and
replaces the distinguished subtree by its underlying irrelevant tree. -/
@[expose] noncomputable def jetKernelTreeMarkedSlotForget
    {I J : Type} (f : J → I) {r : ℕ} (i j : Fin r) :
    JetKernelTreeMarkedSlotIndex (JetKernelTreeLocalIndex ⊕ I) J i j →
      JetKernelTreeLocalIndex ⊕ I := fun t =>
  if hj : j = i then Sum.inr (f (cast (by simp [JetKernelTreeMarkedSlotIndex, hj]) t))
  else cast (by simp [JetKernelTreeMarkedSlotIndex, hj]) t

/-- The underlying reduced tree of an initial-marked tree. -/
@[expose] noncomputable def jetKernelTreeInitialMarkForget
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (I₀ : Type) :
    (h : ℕ) → JetKernelTreeMarkedIndex G
      (fun h => JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G I₀ h) I₀ 0 h →
        JetKernelTreePositiveIndex G I₀ h
  | 0, t => t
  | h + 1, t => by
      let t' : JetKernelTreeMarkedStepIndex G h
          (JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G I₀ h)
          (JetKernelTreeMarkedIndex G
            (fun h => JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G I₀ h) I₀ 0 h) :=
        t
      rcases t' with t | (t | t)
      · exact Sum.inl (jetKernelTreeInitialMarkForget G I₀ h t)
      · exact Sum.inr (Sum.inl (t.1, jetKernelTreeInitialMarkForget G I₀ h t.2))
      · exact Sum.inr (Sum.inr ⟨t.1, t.2.2.1,
          fun j => jetKernelTreeMarkedSlotForget (jetKernelTreeInitialMarkForget G I₀ h)
            t.2.1 j (t.2.2.2 j)⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Replacing the distinguished occurrence by its original initial
endpoint recovers the original signed tree kernel exactly. -/
theorem jetKernelTreeInitialMarkForget_kernel
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) {I₀ : Type} (K₀ : I₀ → JetKernel p) :
    ∀ h t, jetKernelTreeInitialMarkedFamily G D H K₀ h t =
      jetKernelTreePositiveFamily G D H K₀ h (jetKernelTreeInitialMarkForget G I₀ h t) := by
  intro h
  induction h with
  | zero => intro t; rfl
  | succ h ih =>
    intro t
    unfold jetKernelTreeInitialMarkedFamily jetKernelTreeMarkedFamily
    unfold jetKernelTreeInitialMarkForget
    dsimp only
    simp only [Nat.zero_add, Nat.add_zero] at *
    rcases t with t | (t | t)
    · simpa only [jetKernelTreeMarkedStepTerm, Sum.elim_inl,
        jetKernelTreePositiveFamily, jetKernelTreePositiveStepTerm, Sum.elim_inl, Sum.elim_inr,
        jetKernelTreeInitialMarkedFamily] using
          congrArg (JetKernel.normalize (H.normalization h)) (ih t)
    · simpa only [jetKernelTreeMarkedStepTerm, Sum.elim_inr, Sum.elim_inl,
        jetKernelTreePositiveFamily, jetKernelTreePositiveStepTerm, Sum.elim_inl, Sum.elim_inr,
        jetKernelTreeInitialMarkedFamily] using
          congrArg (fun K => ((G.self h t.1 K).normalize (H.normalization h)).trim D (h + 1))
            (ih t.2)
    · change (jetKernelTreeMarkedBranchingTerm G h
        (jetKernelTreePositiveInputFamily G D H K₀ h)
        (jetKernelTreeMarkedFamily G D H (jetKernelTreePositiveInputFamily G D H K₀) K₀ 0 h)
        (H.normalization h) t).trim D (h + 1) = _
      congr 3
      unfold jetKernelTreeMarkedBranchingTerm jetKernelTreeBranchingTerm
      congr 3
      funext j
      dsimp only
      unfold jetKernelTreeMarkedSlot jetKernelTreeMarkedSlotForget
      split_ifs with hj
      · simpa only [jetKernelTreeInitialMarkedFamily, jetKernelTreeInputFamily,
          jetKernelTreePositiveInputFamily, Sum.elim_inr] using
          ih (cast (by simp [JetKernelTreeMarkedSlotIndex, hj]) (t.2.2.2 j))
      · rfl

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelTreeInitialMarkForget_kernel`

```lean
theorem jetKernelTreeInitialMarkForget_kernel
 {p: Fin 2 → ℝ × ℝ} (G: JetKernelIntegration p) (D: InfraredShellData)
 (H: JetKernelPrescribedHistory) {I₀ : Type} (K₀ : I₀ → JetKernel p):
 ∀ h t, jetKernelTreeInitialMarkedFamily G D H K₀ h t =
 jetKernelTreePositiveFamily G D H K₀ h (jetKernelTreeInitialMarkForget G I₀ h t)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
