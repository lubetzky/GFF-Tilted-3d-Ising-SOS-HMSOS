-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelMarks
public import TiltedIsing.Impl.RG.Elementary

import Mathlib.Tactic

/-! # Two occurrence paths and their common scale segment

See the proof of Lemma 5.32 [`lem:marked-source-comparison`]. The two separate segments pay (1/4) each.
The common segment pays (1/2) once out of its (7/8) reserve.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The root scale of the occurrence tree. -/
def OccurrenceTree.rootScale : OccurrenceTree → ℕ
  | .endpoint j | .vertex j _ _ _ _ => j

/-- The scale of a child root is at most the scale at its parent. -/
def OccurrenceTree.ScalesOrdered : OccurrenceTree → Prop
  | .endpoint _ => True
  | .vertex j _ _ _ child => ∀ i, (child i).rootScale ≤ j ∧ (child i).ScalesOrdered

/-- Follow two addresses together until one mark is reached or the
addresses choose different children. Repeated physical labels do not
change the child occurrence used by this recursion. -/
def OccurrenceTree.meetingScale : (T : OccurrenceTree) → Located T → Located T → ℕ
  | .endpoint j, _, _ => j
  | .vertex j _ _ _ child, a, b =>
    match a, b with
    | .descend i u, .descend k v =>
      if h : i = k then (child i).meetingScale u (h.symm ▸ v) else j
    | _, _ => j

private theorem meetingScale_descend {j t l r : ℕ} {child : Fin t → OccurrenceTree}
    (i k : Fin t) (u : Located (child i)) (v : Located (child k)) :
    (OccurrenceTree.vertex j t l r child).meetingScale (.descend i u) (.descend k v) =
      if h : i = k then (child i).meetingScale u (h.symm ▸ v) else j :=
  rfl

/-- Every occurrence scale is bounded by the root scale of its tree. -/
theorem OccurrenceTree.locatedScale_le (T : OccurrenceTree) (h : T.ScalesOrdered)
    (a : Located T) : a.scale ≤ T.rootScale := by
  induction T with
  | endpoint j => cases a; exact le_rfl
  | vertex j t l r child ih =>
    cases a with
    | line i => exact le_rfl
    | entry i k => exact le_rfl
    | descend i u => exact (ih i (h i).2 u).trans (h i).1

/-- Both separate gaps and the common gap have nonnegative lengths. -/
theorem OccurrenceTree.meetingScale_bounds (T : OccurrenceTree) (h : T.ScalesOrdered)
    (a b : Located T) :
    a.scale ≤ T.meetingScale a b ∧ b.scale ≤ T.meetingScale a b ∧
      T.meetingScale a b ≤ T.rootScale := by
  induction T with
  | endpoint j => cases a; cases b; exact ⟨le_rfl, le_rfl, le_rfl⟩
  | vertex j t l r child ih =>
    have ha := (OccurrenceTree.vertex j t l r child).locatedScale_le h a
    have hb := (OccurrenceTree.vertex j t l r child).locatedScale_le h b
    cases a <;> cases b <;> try exact ⟨ha, hb, le_rfl⟩
    rename_i i u k v
    rw [meetingScale_descend]
    by_cases hik : i = k
    · subst k
      rw [dite_eq_left rfl]
      obtain ⟨hu, hv, hm⟩ := ih i (h i).2 u v
      exact ⟨hu, hv, hm.trans (h i).1⟩
    · rw [dite_eq_right hik]
      exact ⟨ha, hb, le_rfl⟩

/-- For coincident marks the shared segment starts at the marked
occurrence itself. -/
theorem OccurrenceTree.meetingScale_self (T : OccurrenceTree) (a : Located T) :
    T.meetingScale a a = a.scale := by
  induction T with
  | endpoint j => cases a; rfl
  | vertex j t l r child ih =>
    cases a with
    | line i => rfl
    | entry i k => rfl
    | descend i u =>
      rw [meetingScale_descend, dite_eq_left rfl]
      exact ih i u

/-- The fixed per-fermion normalization loss leaves the same reserve
at every positive source order. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.32 [`lem:marked-source-comparison`]. -/
theorem item5_sourceDegree_reserve (n m : ℕ) (hn : 2 ≤ n) (he : Even n) (hm : 1 ≤ m)
    (ℓ : ℝ) (hℓ : ℓ ≤ 1 / 192) :
    15 / 16 + (n : ℝ) / 192 ≤ sourceGain n m - ℓ * (n : ℝ) := by
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnℓ := mul_le_mul_of_nonneg_right hℓ hn₀
  by_cases h : n ≤ 6
  · have hn₆ : (n : ℝ) ≤ 6 := by exact_mod_cast h
    linarith [eq_source_gain n m hn he hm]
  · have hn₆ : (6 : ℝ) ≤ n := by exact_mod_cast (show 6 ≤ n by omega)
    have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
    unfold sourceGain
    split_ifs <;> linarith

/-- The precise split of the available (7/8) reserve on the union of
the two paths. The unused reserve on their shared segment is (3/8). -/
theorem item5_memory_sharedSplit (j s t k : ℕ) (hjs : s ≤ j) (hst : t ≤ s) (hsk : k ≤ s) :
    memory (7 / 8) s t * memory (7 / 8) s k * memory (7 / 8) j s =
      (memory (1 / 4) j t * memory (1 / 4) j k) *
        (memory (5 / 8) s t * memory (5 / 8) s k * memory (3 / 8) j s) := by
  simp only [memory, Nat.cast_sub hjs, Nat.cast_sub hst, Nat.cast_sub hsk,
    Nat.cast_sub (hst.trans hjs), Nat.cast_sub (hsk.trans hjs),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Charge the two paths at their actual located addresses. The reserve
before the meeting scale is (5/8) on each separate segment and (3/8)
from the meeting scale to the root. -/
theorem OccurrenceTree.item5_memory_twoPaths (T : OccurrenceTree) (h : T.ScalesOrdered)
    (a b : Located T) :
    let j := T.rootScale
    let s := T.meetingScale a b
    let t := a.scale
    let k := b.scale
    memory (7 / 8) s t * memory (7 / 8) s k * memory (7 / 8) j s =
      (memory (1 / 4) j t * memory (1 / 4) j k) *
        (memory (5 / 8) s t * memory (5 / 8) s k * memory (3 / 8) j s) := by
  obtain ⟨ha, hb, hs⟩ := T.meetingScale_bounds h a b
  exact item5_memory_sharedSplit _ _ _ _ hs ha hb

/-- Both marks on one occurrence still leave (3/8) on the single path.
In particular the birth-shell case has factor one. -/
theorem OccurrenceTree.item5_memory_coincident (T : OccurrenceTree) (h : T.ScalesOrdered)
    (a : Located T) :
    memory (7 / 8) T.rootScale a.scale =
      (memory (1 / 4) T.rootScale a.scale * memory (1 / 4) T.rootScale a.scale) *
        memory (3 / 8) T.rootScale a.scale := by
  simpa only [T.meetingScale_self a, memory, Nat.sub_self, Nat.cast_zero, mul_zero,
    Real.rpow_zero, one_mul] using T.item5_memory_twoPaths h a a

end TiltedIsing.Impl.RG.Packet3
