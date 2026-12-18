-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredStepChange

import Mathlib.Tactic

/-! # Finite signed families through the fixed source trim -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The fixed finite singleton trim is additive on all ordered source
coefficients. Its linear action uses the same sampling rows on every term. -/
noncomputable def KernelChart.item5FiniteSourceTrimAdd (D : KernelChart) (k : ℕ)
    (Z : Item5SamplingWindow) (e : CoefficientRgEdge) : Raw →+ Raw := by
  let T := D.item5FiniteSourceTrim k Z e
  have sub_eq (U V : Raw) : T (U - V) = T U - T V :=
    D.item5_finiteSourceTrim_sub k Z e V U
  have zero_eq : T 0 = 0 := by
    simpa only [sub_self] using sub_eq 0 0
  have neg_eq (U : Raw) : T (-U) = -T U := by
    simpa only [zero_sub, zero_eq] using sub_eq 0 U
  refine { toFun := T, map_zero' := zero_eq, map_add' := ?_ }
  intro U V
  simpa only [sub_neg_eq_add, neg_eq] using sub_eq U (-V)

/-- A signed finite family for the untrimmed field yields the family for
the next positive remainder. The singleton trim acts term by term. -/
theorem Item5CenteredState.next_source_sub_eq_sum_of_field_sum
    {D : KernelChart} {j : ℕ} (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : Item5JointWindow)
    (g g' : JetKernelOneStepPairingData D.p) (e : PosWord)
    {I : Type*} (A : Finset I) (term : I → Raw)
    (h : (∑ i ∈ A, term i) =
      W.field H' Γ' (F.lattice j) g' (e.1 :: e.2) - V.field H Γ (F.lattice j) g (e.1 :: e.2)) :
    (W.next H' Γ' F g').source e - (V.next H Γ F g).source e =
      ∑ i ∈ A, if e.2 = [] then D.item5FiniteSourceTrim (j + 1) (F.sourceTrim j) e.1 (term i)
        else term i := by
  by_cases he : e.2 = []
  · simp only [next, he, ite_true]
    simp only [he] at h
    let T := D.item5FiniteSourceTrimAdd (j + 1) (F.sourceTrim j) e.1
    change T _ - T _ = ∑ i ∈ A, T (term i)
    rw [← map_sub, ← h, map_sum]
  · simpa only [next, he, ite_false] using h.symm

end TiltedIsing.Impl.RG.Packet3
