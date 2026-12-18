-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import Mathlib.Tactic

/-! # Finite word formulas for the recursive operation of GMT17 (6.58) -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- An ordered word with its fields and degree, before attaching its coefficient. -/
abbrev WordShape := Σ d : ℕ, Fin (2 * (d + 1)) → PlaneField

abbrev WeightedWord := Σ d : ℕ, PlaneGroupedMonomial d

def wordShape (M : WeightedWord) : WordShape := ⟨M.1, M.2.field⟩

def weightedWord (u : WordShape) (c : ℂ) : WeightedWord := ⟨u.1, ⟨c, u.2⟩⟩

/-- Sum a function over the occurrences in a finite word polynomial. -/
def TreeWords.sumWords {A : Type*} [AddMonoid A] (P : TreeWords) (f : WeightedWord → A) : A :=
  (P.map f).sum

theorem TreeWords.sumWords_append {A : Type*} [AddMonoid A] (P Q : TreeWords)
    (f : WeightedWord → A) : (P ++ Q).sumWords f = P.sumWords f + Q.sumWords f := by
  simp [TreeWords.sumWords]

theorem TreeWords.sumWords_flatMap {I A : Type*} [AddMonoid A] (l : List I)
    (P : I → TreeWords) (f : WeightedWord → A) :
    TreeWords.sumWords (l.flatMap P) f = (l.map fun i => (P i).sumWords f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, TreeWords.sumWords_append, ih, List.map_cons, List.sum_cons]

theorem TreeWords.sumWords_eq_sum_get {A : Type*} [AddCommMonoid A] (P : TreeWords)
    (f : WeightedWord → A) :
    P.sumWords f = ∑ i : Fin P.length, f (P.get i) := by
  have h := congrArg (fun Q : TreeWords => Q.sumWords f) (List.ofFn_get P)
  simpa only [TreeWords.sumWords, List.map_ofFn, List.sum_ofFn, Function.comp_apply] using h.symm

/-- Evaluation of a finite signed action on a function of its ordered words. -/
def TreeWords.read (P : TreeWords) (f : WordShape → ℂ) : ℂ :=
  P.sumWords fun M => M.2.weight * f (wordShape M)

theorem TreeWords.read_eq_sum_get (P : TreeWords) (f : WordShape → ℂ) :
    P.read f = ∑ i : Fin P.length, (P.get i).2.weight * f (wordShape (P.get i)) :=
  P.sumWords_eq_sum_get _

private def scaleWords (c : ℂ) (P : TreeWords) : TreeWords :=
  P.map fun M => weightedWord (wordShape M) (c * M.2.weight)

private theorem read_scaleWords (c : ℂ) (P : TreeWords) (f : WordShape → ℂ) :
    (scaleWords c P).read f = c * P.read f := by
  simp [scaleWords, TreeWords.read, TreeWords.sumWords, weightedWord, wordShape, Function.comp_def, mul_assoc,
    List.sum_map_mul_left]

private theorem scaleWords_remainderAt (c b : ℂ) (d : ℕ) (w : Fin (2 * (d + 1)) → Leg) :
    remainderAt d (c * b) w = scaleWords c (remainderAt d b w) := by
  rcases d with _ | _ | d <;>
    simp [remainderAt, scaleWords, weightedWord, wordShape]

private theorem prepareWord_eq_scale (z : ℝ) (u : WordShape) (c : ℂ) :
    prepareWord z (weightedWord u c) = scaleWords c (prepareWord z (weightedWord u 1)) := by
  obtain ⟨d, F⟩ := u
  rcases d with _ | _ | d
  · simp only [weightedWord, prepareWord, mul_one, scaleWords, List.map_flatMap]
    congr 1
    funext w
    rw [show rescaleEven z 0 * c * (∏ i, F i (w i)) =
      c * (rescaleEven z 0 * ∏ i, F i (w i)) by ring, scaleWords_remainderAt]
    rfl
  · simp only [weightedWord, prepareWord, mul_one, scaleWords, List.map_flatMap]
    congr 1
    funext w
    rw [show rescaleEven z 1 * c * (∏ i, F i (w i)) =
      c * (rescaleEven z 1 * ∏ i, F i (w i)) by ring, scaleWords_remainderAt]
    rfl
  · simp [weightedWord, prepareWord, scaleWords, wordShape, mul_comm]

/-- Preparation pulls an output word test back by the actual field rescaling and remainder. -/
noncomputable def prepareWordTest (z : ℝ) (f : WordShape → ℂ) (u : WordShape) : ℂ :=
  (prepareWord z (weightedWord u 1)).read f

/-- The finite operation applies to the assembled signed action by linearity. -/
theorem prepareWords_read (z : ℝ) (P : TreeWords) (f : WordShape → ℂ) :
    TreeWords.read (P.flatMap (prepareWord z)) f = P.read (prepareWordTest z f) := by
  unfold TreeWords.read
  rw [TreeWords.sumWords_flatMap]
  change (P.map fun M => (prepareWord z M).read f).sum = _
  congr 1
  apply List.map_congr_left
  intro M _
  obtain ⟨d, ⟨c, F⟩⟩ := M
  exact (congrArg (fun Q : TreeWords => Q.read f) (prepareWord_eq_scale z ⟨d, F⟩ c)).trans
    (read_scaleWords _ _ _)

/-- The signed contraction on one selected word from each child, including the unary carry. -/
noncomputable def contractWordTuple (j : ℕ) (z : ℝ) {s : ℕ}
    (M : Fin (s + 1) → WeightedWord) : TreeWords :=
  (if s = 0 then [M 0] else []) ++ contractFastWords j z M

private theorem map_scale_selection (b : Bool) (u : WordShape) (k c : ℂ) :
    (if b then none else some (weightedWord u (k * c))) =
      (if b then none else some (weightedWord u (k * 1))).map
        (fun M => weightedWord (wordShape M) (c * M.2.weight)) := by
  cases b <;> simp [weightedWord, wordShape, mul_comm]

private theorem contractFastWords_eq_scale (j : ℕ) (z : ℝ) {s : ℕ}
    (u : Fin (s + 1) → WordShape) (c : Fin (s + 1) → ℂ) :
    contractFastWords j z (fun i => weightedWord (u i) (c i)) =
      scaleWords (∏ i, c i) (contractFastWords j z (fun i => weightedWord (u i) 1)) := by
  classical
  simp only [contractFastWords, weightedWord, scaleWords, List.map_flatMap]
  congr 1
  funext d
  rw [List.map_filterMap]
  congr 1
  funext e
  let D : PlaneWickDatum (s + 1) d.val := ⟨fun i => (u i).1, e, fun _ => (0, 0)⟩
  let field : PlaneSlot D.degree → PlaneField := fun b => (u b.1).2 b.2
  let K : ℂ := ((s + 1).factorial : ℂ)⁻¹ * planeExternalSign D *
    planeGroupedConnectedPfaffian (dressedLine j z) Sigma.fst (planeInternalSlots D) field
  simp only [Function.comp_def, Finset.prod_const_one]
  exact map_scale_selection (planeInternalSlots D).isEmpty ⟨d.val, field ∘ e⟩ K (∏ i, c i)

private theorem contractWordTuple_eq_scale (j : ℕ) (z : ℝ) {s : ℕ}
    (u : Fin (s + 1) → WordShape) (c : Fin (s + 1) → ℂ) :
    contractWordTuple j z (fun i => weightedWord (u i) (c i)) =
      scaleWords (∏ i, c i) (contractWordTuple j z (fun i => weightedWord (u i) 1)) := by
  rw [contractWordTuple, contractWordTuple, contractFastWords_eq_scale]
  simp only [scaleWords, List.map_append, List.append_left_inj]
  by_cases hs : s = 0
  · subst s
    simp [weightedWord, wordShape]
  · simp [hs]

/-- A parent test pulled back through the signed truncated expectation of (6.58). -/
noncomputable def contractWordTest (j : ℕ) (z : ℝ) {s : ℕ}
    (f : WordShape → ℂ) (u : Fin (s + 1) → WordShape) : ℂ :=
  (contractWordTuple j z (fun i => weightedWord (u i) 1)).read f

theorem contractWordTuple_read (j : ℕ) (z : ℝ) {s : ℕ}
    (M : Fin (s + 1) → WeightedWord) (f : WordShape → ℂ) :
    (contractWordTuple j z M).read f =
      (∏ i, (M i).2.weight) * contractWordTest j z f (fun i => wordShape (M i)) := by
  unfold contractWordTest
  rw [← read_scaleWords, ← contractWordTuple_eq_scale]
  congr 1

/-- Partition the finite root output by its selected child words. -/
theorem contractChildren_sumWords {A : Type*} [AddCommMonoid A] (j : ℕ) (z : ℝ)
    {s : ℕ} (P : Fin (s + 1) → TreeWords) (f : WeightedWord → A) :
    (contractChildren j z P).sumWords f =
      ∑ i : ∀ t, Fin (P t).length, (contractWordTuple j z (fun t => (P t).get (i t))).sumWords f := by
  classical
  simp only [contractChildren, TreeWords.sumWords_append, contractFastChildren,
    TreeWords.sumWords_flatMap, Finset.sum_map_toList, contractWordTuple, Finset.sum_add_distrib]
  congr 1
  by_cases hs : s = 0
  · subst s
    simp only [ite_true]
    rw [TreeWords.sumWords_eq_sum_get]
    refine Fintype.sum_equiv ((Equiv.piUnique fun t : Fin 1 => Fin (P t).length)).symm _ _ ?_
    intro i
    simp only [TreeWords.sumWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    rfl
  · simp [hs, TreeWords.sumWords]

/-- The finite root contraction is the multilinear word formula with its signs. -/
theorem contractChildren_read (j : ℕ) (z : ℝ) {s : ℕ}
    (P : Fin (s + 1) → TreeWords) (f : WordShape → ℂ) :
    (contractChildren j z P).read f =
      ∑ i : ∀ t, Fin (P t).length, (contractWordTuple j z (fun t => (P t).get (i t))).read f :=
  contractChildren_sumWords j z P _

end TiltedIsing.Impl.Reference.GMT17Printed
