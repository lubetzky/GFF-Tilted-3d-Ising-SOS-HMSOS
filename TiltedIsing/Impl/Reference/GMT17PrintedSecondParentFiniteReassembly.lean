-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondResolveParent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Summing finite child coefficients in the common parent positions -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Contracting finite lists of placed prepared children of fixed valences
agrees with first summing their point coefficients at exactly the same
parent positions. This interchanges the finite child lists and the fully
signed parent operation of (6.58), p. 58. The fast Pfaffian is kept whole
and the ordered retained embedding is unchanged. -/
theorem secondFastParent_sum_children_eq_sum_pointCoefficients
    {s d : ℕ} (degree : Fin (s + 1) → ℕ)
    (P : ∀ i, List (PlaneGroupedMonomial (degree i))) (z : ℝ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (T : Finset Leg)
    (hT : ∀ i (m : Fin (P i).length) j, (((P i).get m).field j).support ⊆ T) :
    let child (i : Fin (s + 1)) (m : Fin (P i).length)
        (u : PlaneSlot degree → T) :=
      ((P i).get m).weight *
        ∏ j : Fin (2 * (degree i + 1)), ((P i).get m).field j (u ⟨i, j⟩).val
    let M (m : ∀ i, Fin (P i).length) (i : Fin (s + 1)) : Σ d, PlaneGroupedMonomial d :=
      ⟨degree i, (P i).get (m i)⟩
    (∑ m : ∀ i, Fin (P i).length, (contractFastWords 1 z (M m)).symbol d c k) =
      ((s + 1).factorial : ℂ)⁻¹ *
        ∑ e, ∑ u : PlaneSlot degree → T,
          (∏ i, ∑ m : Fin (P i).length, child i m u) *
            parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (u b).val) e c k := by
  classical
  intro child M
  let B : ℂ := ((s + 1).factorial : ℂ)⁻¹
  let I := ∀ i, Fin (P i).length
  let E := Fin (2 * (d + 1)) ↪ PlaneSlot degree
  let U := PlaneSlot degree → T
  let C (e : E) (u : U) :=
    parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (u b).val) e c k
  let f (m : I) (e : E) (u : U) := (∏ i, child i (m i) u) * C e u
  have hword (m : I) :
      (contractFastWords 1 z (M m)).symbol d c k = B * ∑ e : E, ∑ u : U, f m e u := by
    let F (b : PlaneSlot degree) := ((P b.1).get (m b.1)).field b.2
    rw [contractFastWords_symbol_ordered]
    change B * (∏ i, ((P i).get (m i)).weight) *
      (∑ e : E, parentOrderedSymbol (dressedLine 1 z) F e c k) = _
    have hs (e : E) : parentOrderedSymbol (dressedLine 1 z) F e c k =
        ∑ u : U, (∏ b, F b (u b).val) * C e u :=
      parentOrderedSymbol_eq_sum_points _ _ _ _ _ _ (fun b => hT b.1 (m b.1) b.2)
    simp_rw [hs]
    rw [mul_assoc]
    apply congrArg (B * ·)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [f, child, Finset.prod_mul_distrib]
    rw [Fintype.prod_sigma (fun b : PlaneSlot degree => F b (u b).val)]
    ring
  change (∑ m : I, (contractFastWords 1 z (M m)).symbol d c k) =
    B * ∑ e : E, ∑ u : U, (∏ i, ∑ m : Fin (P i).length, child i m u) * C e u
  simp_rw [hword]
  rw [← Finset.mul_sum]
  apply congrArg (B * ·)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [f, ← Finset.sum_mul]
  rw [Fintype.prod_sum]

end TiltedIsing.Impl.Reference.GMT17Printed
