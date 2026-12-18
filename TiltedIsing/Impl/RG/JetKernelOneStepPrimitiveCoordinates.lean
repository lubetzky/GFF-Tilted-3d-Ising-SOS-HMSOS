-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveData
import Mathlib.Tactic

/-! # Actual endpoint rows in the spatial coordinates

 The relative occurrence and its owner recover the
original labelled position exactly. This is used for both orientations
of every parent edge.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The relative labelled position of an actual occurrence. -/
@[expose] noncomputable def jetKernelOneStepRelativeOccurrence
    {r N : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (j : Fin N) : JetLeg × (ℤ × ℤ) :=
  (y (a.owner j)).val (a.wordSlot j)

/-- The inverse spatial bijection restores each original occurrence
by adding exactly its own child's anchor. -/
theorem jetKernelOneStepSpatialEquiv_symm_occurrence
    {r N : ℕ} (a : GaussianOccurrenceFamily (Fin r) N) (root : Fin r)
    (pivot : (i : Fin r) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin r → ℤ × ℤ // x root = 0}) (j : Fin N) :
    ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot).symm
      (y, x)).val j =
      ((jetKernelOneStepRelativeOccurrence a pivot y j).1,
        (jetKernelOneStepRelativeOccurrence a pivot y j).2 + x.val (a.owner j)) := by
  have hh : a.wordSlotsEquiv.symm j = ⟨a.owner j, a.wordSlot j⟩ := by
    apply a.wordSlotsEquiv.injective
    exact (a.wordSlotsEquiv.apply_symm_apply j).trans (a.get_wordSlot j).symm
  change (((y (a.wordSlotsEquiv.symm j).1).val (a.wordSlotsEquiv.symm j).2).1,
    ((y (a.wordSlotsEquiv.symm j).1).val (a.wordSlotsEquiv.symm j).2).2 +
      x.val (a.wordSlotsEquiv.symm j).1) = _
  rw [hh]
  rfl

/-- The selected original black occurrence on a rooted history line. -/
@[expose] noncomputable def jetKernelOneStepParentBlackSlot {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (v : {v : Fin (r + 1) // v ≠ root}) : Fin (q + q + n) :=
  Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val
    (jetKernelOneStepParentLineIndex h.1.val h.1.property root v)))

/-- The selected original white occurrence on a rooted history line. -/
@[expose] noncomputable def jetKernelOneStepParentWhiteSlot {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (v : {v : Fin (r + 1) // v ≠ root}) : Fin (q + q + n) :=
  Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val
    (jetKernelOneStepParentLineIndex h.1.val h.1.property root v)))

/-- An actual selected line has precisely the child and parent owners,
in one of its two possible black/white orientations. -/
theorem jetKernelOneStep_parent_slot_owners {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (v : {v : Fin (r + 1) // v ≠ root}) :
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    (a.owner b = v.val ∧ a.owner w = renormalizedAnchorParent G
      (wickSpanningTrees_isTree h.1.property).connected root v) ∨
    (a.owner b = renormalizedAnchorParent G
      (wickSpanningTrees_isTree h.1.property).connected root v ∧ a.owner w = v.val) := by
  exact Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints h.1.val h.1.property
    root a.blackVertex a.whiteVertex h.2 v)

/-- The two labelled positions of a parent line when the parent anchor
is zero and the child's anchor is `t`. -/
@[expose] noncomputable def jetKernelOneStepParentEndpoints {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (v : {v : Fin (r + 1) // v ≠ root}) (t : ℤ × ℤ) :
    (JetLeg × (ℤ × ℤ)) × (JetLeg × (ℤ × ℤ)) :=
  let b := jetKernelOneStepParentBlackSlot a h root v
  let w := jetKernelOneStepParentWhiteSlot a h root v
  let l := jetKernelOneStepRelativeOccurrence a pivot y b
  let m := jetKernelOneStepRelativeOccurrence a pivot y w
  ((l.1, l.2 + if a.owner b = v.val then t else 0),
    (m.1, m.2 + if a.owner b = v.val then 0 else t))

/-- The actual dimensionless row, with its unchanged lattice measure
factor `s²` and its actual selected relative endpoint offsets. -/
@[expose] noncomputable def jetKernelOneStepParentRow {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (κ s : ℝ) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (v : {v : Fin (r + 1) // v ≠ root}) (t : ℤ × ℤ) : ℝ :=
  let z := jetKernelOneStepParentEndpoints a h root pivot y v t
  s ^ 2 * (‖g z.1 z.2‖ * jetKernelOneStepLineWeight κ s (z.1.2 - z.2.2))

set_option backward.isDefEq.respectTransparency false in
/-- G1 bounds the actual parent row uniformly in the entire relative
child configuration, including both black/white orientations. -/
theorem jetKernelOneStepParentRow_summable {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s B : ℝ)
    (hgs : ∀ l m, Summable (fun x => ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgB : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ B)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (v : {v : Fin (r + 1) // v ≠ root}) :
    Summable (jetKernelOneStepParentRow a g κ s root pivot h y v) ∧
      (∑' t, jetKernelOneStepParentRow a g κ s root pivot h y v t) ≤ s ^ 2 * B := by
  let b := jetKernelOneStepParentBlackSlot a h root v
  let w := jetKernelOneStepParentWhiteSlot a h root v
  let l := jetKernelOneStepRelativeOccurrence a pivot y b
  let m := jetKernelOneStepRelativeOccurrence a pivot y w
  have hh := jetKernelOneStep_pair_row_sum g ht κ s B l.1 m.1 l.2 m.2
    (hgs l.1 m.1) (hgB l.1 m.1)
  let F := fun t : ℤ × ℤ => s ^ 2 *
    (‖g (l.1, l.2 + if a.owner b = v.val then t else 0)
      (m.1, m.2 + if a.owner b = v.val then 0 else t)‖ *
      jetKernelOneStepLineWeight κ s
        ((l.2 + if a.owner b = v.val then t else 0) -
          (m.2 + if a.owner b = v.val then 0 else t)))
  change Summable F ∧ (∑' t, F t) ≤ s ^ 2 * B
  dsimp only [F]
  by_cases hb : a.owner b = v.val
  · simp only [hb, ite_true, add_zero]
    exact ⟨hh.1.1.mul_left _, (tsum_mul_left.trans_le
      (mul_le_mul_of_nonneg_left hh.1.2 (sq_nonneg s)))⟩
  · simp only [hb, ite_false, add_zero]
    exact ⟨hh.2.1.mul_left _, (tsum_mul_left.trans_le
      (mul_le_mul_of_nonneg_left hh.2.2 (sq_nonneg s)))⟩

/-- Translating both endpoints to the parent anchor gives exactly the
selected row; no spatial estimate or absolute-value inequality is used. -/
theorem jetKernelOneStepParentRow_eq {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s : ℝ) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0})
    (v : {v : Fin (r + 1) // v ≠ root}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    jetKernelOneStepParentRow a g κ s root pivot h y v
        (x.val v.val - x.val (renormalizedAnchorParent G
          (wickSpanningTrees_isTree h.1.property).connected root v)) =
      s ^ 2 * (‖g (z b) (z w)‖ * jetKernelOneStepLineWeight κ s ((z b).2 - (z w).2)) := by
  dsimp only
  rw [jetKernelOneStepSpatialEquiv_symm_occurrence,
    jetKernelOneStepSpatialEquiv_symm_occurrence]
  let b := jetKernelOneStepParentBlackSlot a h root v
  let w := jetKernelOneStepParentWhiteSlot a h root v
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root v
  let l := jetKernelOneStepRelativeOccurrence a pivot y b
  let m := jetKernelOneStepRelativeOccurrence a pivot y w
  have hh := jetKernelOneStep_parent_slot_owners a h root v
  change (a.owner b = v.val ∧ a.owner w = P) ∨
    (a.owner b = P ∧ a.owner w = v.val) at hh
  change s ^ 2 * (‖g (l.1, l.2 + if a.owner b = v.val then x.val v.val - x.val P else 0)
      (m.1, m.2 + if a.owner b = v.val then 0 else x.val v.val - x.val P)‖ *
      jetKernelOneStepLineWeight κ s
        ((l.2 + if a.owner b = v.val then x.val v.val - x.val P else 0) -
          (m.2 + if a.owner b = v.val then 0 else x.val v.val - x.val P))) =
    s ^ 2 * (‖g (l.1, l.2 + x.val (a.owner b)) (m.1, m.2 + x.val (a.owner w))‖ *
      jetKernelOneStepLineWeight κ s
        ((l.2 + x.val (a.owner b)) - (m.2 + x.val (a.owner w))))
  rcases hh with ⟨hb, hw⟩ | ⟨hb, hw⟩
  · simp only [hb, hw, ite_true, add_zero]
    have ht' := ht (x.val P) (l.1, l.2 + (x.val v.val - x.val P)) (m.1, m.2)
    dsimp only at ht'
    have he : l.2 + (x.val v.val - x.val P) + x.val P = l.2 + x.val v.val := by abel
    rw [he] at ht'
    rw [ht']
    congr 3
    abel
  · have hn : P ≠ v.val := (renormalizedAnchorParent_adj G
        (wickSpanningTrees_isTree h.1.property).connected root v).ne.symm
    simp only [hb, hw, hn, ite_false, add_zero]
    have ht' := ht (x.val P) (l.1, l.2) (m.1, m.2 + (x.val v.val - x.val P))
    dsimp only at ht'
    have he : m.2 + (x.val v.val - x.val P) + x.val P = m.2 + x.val v.val := by abel
    rw [he] at ht'
    rw [ht']
    congr 3
    abel

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelOneStepSpatialEquiv_symm_occurrence`

```lean
theorem jetKernelOneStepSpatialEquiv_symm_occurrence
 {r N: ℕ} (a: GaussianOccurrenceFamily (Fin r) N) (root: Fin r)
 (pivot: (i: Fin r) → Fin (a.words i).length)
 (y: JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
 (x: {x: Fin r → ℤ × ℤ // x root = 0}) (j: Fin N):
 ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ) a root pivot).symm
 (y, x)).val j =
 ((jetKernelOneStepRelativeOccurrence a pivot y j).1,
 (jetKernelOneStepRelativeOccurrence a pivot y j).2 + x.val (a.owner j))
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `jetKernelOneStep_parent_slot_owners`

```lean
theorem jetKernelOneStep_parent_slot_owners {r q n: ℕ}
 (a: GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
 (h: JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
 (root: Fin (r + 1)) (v: {v: Fin (r + 1) // v ≠ root}):
 let b := jetKernelOneStepParentBlackSlot a h root v
 let w := jetKernelOneStepParentWhiteSlot a h root v
 let G := forestEdgeSetGraph (fun e: ForestPair (Fin (r + 1)) => e.1.1)
 (fun e => e.1.2) h.1.val
 (a.owner b = v.val ∧ a.owner w = renormalizedAnchorParent G
 (wickSpanningTrees_isTree h.1.property).connected root v) ∨
 (a.owner b = renormalizedAnchorParent G
 (wickSpanningTrees_isTree h.1.property).connected root v ∧ a.owner w = v.val)
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `jetKernelOneStepParentRow_summable`

```lean
theorem jetKernelOneStepParentRow_summable {r q n: ℕ}
 (a: GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
 (g: (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
 (ht: ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
 (κ s B: ℝ)
 (hgs: ∀ l m, Summable (fun x => ‖g (l, x) (m, 0)‖ *
 jetKernelOneStepLineWeight κ s x))
 (hgB: ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
 jetKernelOneStepLineWeight κ s x) ≤ B)
 (root: Fin (r + 1)) (pivot: (i: Fin (r + 1)) → Fin (a.words i).length)
 (h: JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
 (y: JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
 (v: {v: Fin (r + 1) // v ≠ root}):
 Summable (jetKernelOneStepParentRow a g κ s root pivot h y v) ∧
 (∑' t, jetKernelOneStepParentRow a g κ s root pivot h y v t) ≤ s ^ 2 * B
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `jetKernelOneStepParentRow_eq`

```lean
theorem jetKernelOneStepParentRow_eq {r q n: ℕ}
 (a: GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
 (g: (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
 (ht: ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
 (κ s: ℝ) (root: Fin (r + 1))
 (pivot: (i: Fin (r + 1)) → Fin (a.words i).length)
 (h: JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
 (y: JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
 (x: {x: Fin (r + 1) → ℤ × ℤ // x root = 0})
 (v: {v: Fin (r + 1) // v ≠ root}):
 let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
 a root pivot).symm (y,x)).val
 let b := jetKernelOneStepParentBlackSlot a h root v
 let w := jetKernelOneStepParentWhiteSlot a h root v
 let G := forestEdgeSetGraph (fun e: ForestPair (Fin (r + 1)) => e.1.1)
 (fun e => e.1.2) h.1.val
 jetKernelOneStepParentRow a g κ s root pivot h y v
 (x.val v.val - x.val (renormalizedAnchorParent G
 (wickSpanningTrees_isTree h.1.property).connected root v)) =
 s ^ 2 * (‖g (z b) (z w)‖ * jetKernelOneStepLineWeight κ s ((z b).2 - (z w).2))
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 
-/
