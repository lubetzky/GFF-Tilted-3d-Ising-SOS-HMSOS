-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Paths
import Mathlib.Tactic

/-! # Edge-by-edge use of the two-path reserve -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_memory_self (γ : ℝ) (j : ℕ) : memory γ j j = 1 := by
  simp [memory]

private theorem item5_memory_chain (γ : ℝ) {j s k : ℕ} (hjs : s ≤ j) (hsk : k ≤ s) :
    memory γ j s * memory γ s k = memory γ j k := by
  simp only [memory, Nat.cast_sub hjs, Nat.cast_sub hsk, Nat.cast_sub (hsk.trans hjs),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Multiply one reserve over each edge descending to the mark. -/
noncomputable def OccurrenceTree.item5PathWeight (γ : ℝ) :
    (T : OccurrenceTree) → Located T → ℝ
  | .endpoint _, _ => 1
  | .vertex j _ _ _ child, .descend i a =>
      memory γ j (child i).rootScale * (child i).item5PathWeight γ a
  | .vertex _ _ _ _ _, _ => 1

/-- Multiply over the union of two located paths, visiting a common
edge only once. The two paths are distinguished by occurrence. -/
noncomputable def OccurrenceTree.item5PathUnionWeight (γ : ℝ) :
    (T : OccurrenceTree) → Located T → Located T → ℝ
  | .endpoint _, _, _ => 1
  | .vertex j _ _ _ child, .descend i a, .descend k b =>
      if hk : i = k then
        memory γ j (child i).rootScale * (child i).item5PathUnionWeight γ a (hk.symm ▸ b)
      else
        (memory γ j (child i).rootScale * (child i).item5PathWeight γ a) *
          (memory γ j (child k).rootScale * (child k).item5PathWeight γ b)
  | .vertex j t l r child, a, b =>
      (OccurrenceTree.vertex j t l r child).item5PathWeight γ a *
        (OccurrenceTree.vertex j t l r child).item5PathWeight γ b

/-- The product over one located path telescopes at its birth scale. -/
theorem OccurrenceTree.item5PathWeight_eq_memory (γ : ℝ)
    (T : OccurrenceTree) (h : T.ScalesOrdered) (a : Located T) :
    T.item5PathWeight γ a = memory γ T.rootScale a.scale := by
  induction T with
  | endpoint j => cases a; exact (item5_memory_self γ j).symm
  | vertex j t l r child ih =>
    cases a with
    | line i => exact (item5_memory_self γ j).symm
    | entry i k => exact (item5_memory_self γ j).symm
    | descend i a =>
      change memory γ j (child i).rootScale * (child i).item5PathWeight γ a = memory γ j a.scale
      rw [ih i (h i).2]
      exact item5_memory_chain γ (h i).1 ((child i).locatedScale_le (h i).2 a)

/-- The edge product over the union consists of the common path to the
meeting occurrence and the two separated paths below it. -/
theorem OccurrenceTree.item5PathUnionWeight_eq_memory (γ : ℝ)
    (T : OccurrenceTree) (h : T.ScalesOrdered) (a b : Located T) :
    let j := T.rootScale
    let s := T.meetingScale a b
    T.item5PathUnionWeight γ a b = memory γ j s * memory γ s a.scale * memory γ s b.scale := by
  induction T with
  | endpoint j =>
    cases a
    cases b
    change (1 : ℝ) = memory γ j j * memory γ j j * memory γ j j
    simp only [item5_memory_self, mul_one]
  | vertex j t l r child ih =>
    let V := OccurrenceTree.vertex j t l r child
    have hstop (u v : Located V)
        (hu : V.item5PathUnionWeight γ u v = V.item5PathWeight γ u * V.item5PathWeight γ v)
        (hm : V.meetingScale u v = j) :
        V.item5PathUnionWeight γ u v =
          memory γ j (V.meetingScale u v) * memory γ (V.meetingScale u v) u.scale *
            memory γ (V.meetingScale u v) v.scale := by
      have hV : V.rootScale = j := rfl
      rw [hu, hm, V.item5PathWeight_eq_memory γ h u, V.item5PathWeight_eq_memory γ h v,
        hV, item5_memory_self, one_mul]
    cases a <;> cases b <;> try exact hstop _ _ rfl rfl
    rename_i i a k b
    have hmeet :
        V.meetingScale (.descend i a) (.descend k b) =
          if hk : i = k then (child i).meetingScale a (hk.symm ▸ b) else j := rfl
    have hweight :
        V.item5PathUnionWeight γ (.descend i a) (.descend k b) =
          if hk : i = k then memory γ j (child i).rootScale *
            (child i).item5PathUnionWeight γ a (hk.symm ▸ b)
          else (memory γ j (child i).rootScale * (child i).item5PathWeight γ a) *
            (memory γ j (child k).rootScale * (child k).item5PathWeight γ b) := rfl
    change V.item5PathUnionWeight γ (.descend i a) (.descend k b) = memory γ j
      (V.meetingScale (.descend i a) (.descend k b)) * memory γ
      (V.meetingScale (.descend i a) (.descend k b)) a.scale * memory γ
      (V.meetingScale (.descend i a) (.descend k b)) b.scale
    rw [hweight, hmeet]
    by_cases hik : i = k
    · subst k
      simp only [dite_true]
      rw [ih i (h i).2]
      have hs := ((child i).meetingScale_bounds (h i).2 a b).2.2
      rw [← mul_assoc, ← mul_assoc, item5_memory_chain γ (h i).1 hs]
    · simp only [dite_eq_right hik, item5_memory_self, one_mul]
      rw [item5PathWeight_eq_memory γ _ (h i).2, item5PathWeight_eq_memory γ _ (h k).2,
        item5_memory_chain γ (h i).1 ((child i).locatedScale_le (h i).2 a),
        item5_memory_chain γ (h k).1 ((child k).locatedScale_le (h k).2 b)]

/-- The product of available reserves on distinct edges pays the two
(1/4) paths. Only the (1/2) total charge is spent on their common edges. -/
theorem OccurrenceTree.item5PathUnionWeight_charge (T : OccurrenceTree) (h : T.ScalesOrdered)
    (a b : Located T) :
    let j := T.rootScale
    let s := T.meetingScale a b
    let t := a.scale
    let k := b.scale
    T.item5PathUnionWeight (7 / 8) a b =
      (memory (1 / 4) j t * memory (1 / 4) j k) *
        (memory (5 / 8) s t * memory (5 / 8) s k * memory (3 / 8) j s) := by
  rw [T.item5PathUnionWeight_eq_memory _ h a b]
  calc
    _ = memory (7 / 8) (T.meetingScale a b) a.scale *
        memory (7 / 8) (T.meetingScale a b) b.scale *
        memory (7 / 8) T.rootScale (T.meetingScale a b) := by ring
    _ = _ := T.item5_memory_twoPaths h a b

end TiltedIsing.Impl.RG.Packet3
