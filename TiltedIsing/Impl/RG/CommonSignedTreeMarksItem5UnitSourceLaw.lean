-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteUnitSource

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksCovarianceDatumReassembly
import Mathlib.Tactic

/-! # The exterior and balance laws for a fixed-edge unit insertion -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem sourceLocal_law (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) :
    SourceLaw (fun e => sourceLocal e.1 (Γ e.1)) := by
  intro e n l x
  by_cases hn : n = 2
  · subst n
    constructor
    · intro π
      simpa only [sourceLocal, liftBilinear, sourceRGRawSector, dite_true, Function.comp_def] using
        (sourceBilinearAlternating_comp _ (fun i => (l i).1) (fun i => (l i).2)
          (fun i => x i - anchor e.1) π)
    · intro h
      have hbal : ¬ InfraredBalancedLabels (fun i => (l i).1) :=
        fun hb => h ⟨le_rfl, ⟨1, rfl⟩, hb⟩
      simp only [sourceLocal, liftBilinear, sourceRGRawSector, dite_true,
        sourceBilinearAlternating, jetKernelOneStepAlternating]
      have hzero (π : Equiv.Perm (Fin 2)) :
          ¬ ((l (π 0)).1.val % 2 = 0 ∧ (l (π 1)).1.val % 2 = 1) := by
        rintro ⟨h₀, h₁⟩
        apply hbal
        apply (balanced_comp_perm (fun i => (l i).1) π).mp
        unfold InfraredBalancedLabels
        simp only [Finset.card_filter, Fin.sum_univ_two, Function.comp_apply, h₀, h₁,
          zero_ne_one, one_ne_zero, ite_true, ite_false, add_zero, zero_add]
      rw [Finset.sum_eq_zero, mul_zero]
      intro π _
      simp only [Function.comp_apply]
      rw [ite_eq_right (fun h => hzero π ⟨h.1, h.2.1⟩), mul_zero]
  · simp [sourceLocal, liftBilinear, sourceRGRawSector, hn]

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The fixed-edge insertion satisfies the same exterior sign and
balanced degree law as the positive endpoints used in the trim. -/
theorem withUnitSource_initial_law (P : Item5PrimitivePrefix D)
    (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) :
    SourceLaw (P.withUnitSource k e v w).initial := by
  intro f n l x
  by_cases h : k = 0 ∧ f.2 = []
  · simpa only [withUnitSource, h, true_and, ite_true] using
      sourceLocal_law (fun g a b => if g = e ∧ a = v ∧ b = w then 1 else 0) f n l x
  · simp [withUnitSource, h]

/-- The chronological endpoint switch never changes the factored
positive source itself. -/
theorem withUnitSource_initial_eq (P Q : Item5PrimitivePrefix D)
    (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) :
    (P.withUnitSource k e v w).initial = (Q.withUnitSource k e v w).initial := rfl

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
