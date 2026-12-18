-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedLocal
public import TiltedIsing.Impl.Reference.GMT17PrintedRemainder
public import TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedPfaffian
import Mathlib.Tactic

/-! # Finite connected contraction at a printed node

The input is a single ordered collection of field occurrences from the
children of one vertex. The external selection moves those occurrences
to the front. The rest are contracted by the finite truncated
expectation. Field differences remain within their own occurrences.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- The complementary fast occurrences in their unreordered input order
in (6.58)–(6.59), pp. 58–59. -/
noncomputable def fastSlots {n N : ℕ} (external : Fin n ↪ Fin N) : List (Fin N) := by
  classical
  exact (List.finRange N).filter fun b => decide (b ∉ Set.range external)

/-- The shuffle sign in (6.59), p. 59, using the input word ordered by
its slots and moving the selected slow fields to the front. -/
noncomputable def selectionSign {n N : ℕ} (external : Fin n ↪ Fin N) : ℂ := by
  let output := List.ofFn external ++ fastSlots external
  exact (-1 : ℂ) ^ (Finset.univ.filter fun ab : Fin N × Fin N =>
    ab.1 < ab.2 ∧ output.idxOf ab.2 < output.idxOf ab.1).card

/-- The signed contraction factor of (6.58)–(6.59), pp. 58–59, before
testing the surviving fields. -/
noncomputable def selectedNodeFactor (j : ℕ) (z : ℝ) {s n N : ℕ}
    (child : Fin N → Fin (s + 1)) (field : Fin N → PlaneField)
    (external : Fin n ↪ Fin N) : ℂ :=
  ((s + 1).factorial : ℂ)⁻¹ * selectionSign external *
    planeGroupedConnectedPfaffian (dressedLine j z) child (fastSlots external) field

/-- The finite selected coefficient of (6.58)–(6.59), pp. 58–59.
The partition Pfaffian is the finite connected expectation. The
external coefficient includes any surviving difference or derivative
as part of the word test, as required by (6.64)–(6.65), p. 61. -/
noncomputable def selectedNodeCoefficient (j : ℕ) (z : ℝ) {s n N : ℕ}
    (child : Fin N → Fin (s + 1)) (field : Fin N → PlaneField)
    (external : Fin n ↪ Fin N) (q : Probe (j + 1) n) : ℂ :=
  selectedNodeFactor j z child field external * wordTest q (fun i => field (external i))

private theorem singleton_partition_parts (P : Finpartition (Finset.univ : Finset (Fin 1))) :
    P.parts = {Finset.univ} := by
  have hne : (Finset.univ : Finset (Fin 1)) ≠ ⊥ := by simp
  have hpart (u : Finset (Fin 1)) (hu : u ∈ P.parts) : u = Finset.univ := by
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hu)
    exact Finset.eq_univ_iff_forall.mpr fun y => (Subsingleton.elim y x).symm ▸ hx
  obtain ⟨u, hu⟩ := P.parts_nonempty hne
  ext v
  constructor
  · intro hv
    rw [hpart v hv, Finset.mem_singleton]
  · intro hv
    have he : v = u := (Finset.mem_singleton.mp hv).trans (hpart u hu).symm
    exact he.symm ▸ hu

private theorem singleton_partition_eq_top
    (P : Finpartition (Finset.univ : Finset (Fin 1))) : P = ⊤ :=
  Finpartition.ext ((singleton_partition_parts P).trans (singleton_partition_parts ⊤).symm)

private theorem unary_pfaffian_no_fast {N : ℕ} (C : Leg → Leg → ℂ)
    (child : Fin N → Fin 1) (field : Fin N → PlaneField) :
    planeGroupedConnectedPfaffian C child [] field = 1 := by
  classical
  simp only [planeGroupedConnectedPfaffian, List.length_nil, planePfaffian, mul_one]
  rw [Finset.sum_eq_single_of_mem ⊤ (Finset.mem_univ _) (fun P _ h =>
    False.elim (h (singleton_partition_eq_top P)))]
  rw [singleton_partition_parts]
  norm_num

/-- The unary (1/1!) term of (6.52) and (6.58) transmits the entire
word if all its fields are slow. This check uses the actual signed
partition Pfaffian even when the fast complement is empty. -/
theorem selectedNodeFactor_unary_all_slow (j : ℕ) (z : ℝ) {n : ℕ}
    (child : Fin n → Fin 1) (field : Fin n → PlaneField) :
    selectedNodeFactor j z child field (Function.Embedding.refl _) = 1 := by
  have hfast : fastSlots (Function.Embedding.refl (Fin n)) = [] := by
    simp [fastSlots]
  have hsign : selectionSign (Function.Embedding.refl (Fin n)) = 1 := by
    have hout : List.ofFn (Function.Embedding.refl (Fin n)) = List.finRange n := rfl
    simp only [selectionSign, hout, hfast, List.append_nil, List.idxOf_finRange]
    rw [show (Finset.univ.filter fun ab : Fin n × Fin n =>
        ab.1 < ab.2 ∧ (ab.2 : ℕ) < (ab.1 : ℕ)) = ∅ by
      apply Finset.filter_eq_empty_iff.mpr
      intro ab _
      exact fun h => (not_lt_of_ge h.1.le) h.2]
    simp
  simp [selectedNodeFactor, hsign, hfast, unary_pfaffian_no_fast]

/-- The unary term of (6.52), p. 54, on the ordered slow probes. -/
theorem selectedNodeCoefficient_unary_all_slow (j : ℕ) (z : ℝ) {n : ℕ}
    (child : Fin n → Fin 1) (field : Fin n → PlaneField) (q : Probe (j + 1) n) :
    selectedNodeCoefficient j z child field (Function.Embedding.refl _) q = wordTest q field := by
  rw [selectedNodeCoefficient, selectedNodeFactor_unary_all_slow, one_mul]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
