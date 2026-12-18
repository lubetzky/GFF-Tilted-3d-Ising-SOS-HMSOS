-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
import Mathlib.Tactic

/-! # Parent lines of a BBF datum over an additive spatial group

The occurrence reindexing and translated line bounds use only the additive
group structure. In particular the position variable can be a torus class.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable {X : Type*} [AddCommGroup X]

/-- An original slot in the relative coordinates of its owner. -/
@[expose] noncomputable def jetBBFRelativeOccurrence
    {r N : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := X) a pivot)
    (j : Fin N) : JetLeg × X :=
  (y (a.owner j)).val (a.wordSlot j)

/-- The inverse spatial bijection restores each original occurrence
by adding exactly its own child's anchor. -/
theorem jetBBFSpatialEquiv_symm_occurrence
    {r N : ℕ} (a : GaussianOccurrenceFamily (Fin r) N) (root : Fin r)
    (pivot : (i : Fin r) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := X) a pivot)
    (x : {x : Fin r → X // x root = 0}) (j : Fin N) :
    ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := X) a root pivot).symm
      (y, x)).val j =
      ((jetBBFRelativeOccurrence a pivot y j).1,
        (jetBBFRelativeOccurrence a pivot y j).2 + x.val (a.owner j)) := by
  have hh : a.wordSlotsEquiv.symm j = ⟨a.owner j, a.wordSlot j⟩ := by
    apply a.wordSlotsEquiv.injective
    exact (a.wordSlotsEquiv.apply_symm_apply j).trans (a.get_wordSlot j).symm
  change (((y (a.wordSlotsEquiv.symm j).1).val (a.wordSlotsEquiv.symm j).2).1,
    ((y (a.wordSlotsEquiv.symm j).1).val (a.wordSlotsEquiv.symm j).2).2 +
      x.val (a.wordSlotsEquiv.symm j).1) = _
  rw [hh]
  rfl

/-- Primitive (G1) is unchanged by the two actual endpoint offsets and
by either orientation of the parent line. The counting measure remains
the original lattice measure. -/
theorem jetBBF_pair_row_sum
    (g : (JetLeg × X) → (JetLeg × X) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (W : X → ℝ) (B : ℝ) (a b : JetLeg) (u v : X)
    (hgs : Summable (fun x => ‖g (a, x) (b, 0)‖ *
      W x))
    (hgB : (∑' x, ‖g (a, x) (b, 0)‖ *
      W x) ≤ B) :
    (Summable (fun x => ‖g (a, u + x) (b, v)‖ *
      W (u + x - v)) ∧
      (∑' x, ‖g (a, u + x) (b, v)‖ *
        W (u + x - v)) ≤ B) ∧
    (Summable (fun x => ‖g (a, u) (b, v + x)‖ *
      W (u - (v + x))) ∧
      (∑' x, ‖g (a, u) (b, v + x)‖ *
        W (u - (v + x))) ≤ B) := by
  have he (x y : X) : g (a, x) (b, y) = g (a, x - y) (b, 0) := by
    simpa only [add_neg_cancel, ← sub_eq_add_neg] using
      (ht (-y) (a, x) (b, y)).symm
  let F := fun x => ‖g (a, x) (b, 0)‖ * W x
  let e : X ≃ X := (Equiv.addLeft u).trans (Equiv.addRight (-v))
  let e' : X ≃ X :=
    (Equiv.addLeft v).trans ((Equiv.neg X).trans (Equiv.addLeft u))
  have h₁ : (fun x => ‖g (a, u + x) (b, v)‖ *
      W (u + x - v)) = F ∘ e := by
    funext x
    rw [he]
    simp only [F, e, Function.comp_apply, Equiv.trans_apply, Equiv.coe_addLeft,
      Equiv.coe_addRight, sub_eq_add_neg]
  have h₂ : (fun x => ‖g (a, u) (b, v + x)‖ *
      W (u - (v + x))) = F ∘ e' := by
    funext x
    rw [he]
    simp only [F, e', Function.comp_apply, Equiv.trans_apply, Equiv.coe_addLeft,
      Equiv.neg_apply, sub_eq_add_neg]
  rw [h₁, h₂]
  exact ⟨⟨e.summable_iff.mpr hgs, (e.tsum_eq F).trans_le hgB⟩,
    ⟨e'.summable_iff.mpr hgs, (e'.tsum_eq F).trans_le hgB⟩⟩

/-- The two labelled positions of a parent line when the parent anchor
is zero and the child's anchor is `t`. -/
@[expose] noncomputable def jetBBFParentEndpoints {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := X) a pivot)
    (v : {v : Fin (r + 1) // v ≠ root}) (t : X) :
    (JetLeg × X) × (JetLeg × X) :=
  let b := jetKernelOneStepParentBlackSlot a h root v
  let w := jetKernelOneStepParentWhiteSlot a h root v
  let l := jetBBFRelativeOccurrence a pivot y b
  let m := jetBBFRelativeOccurrence a pivot y w
  ((l.1, l.2 + if a.owner b = v.val then t else 0),
    (m.1, m.2 + if a.owner b = v.val then 0 else t))

/-- The actual dimensionless row, with its unchanged lattice measure
factor `s²` and its actual selected relative endpoint offsets. -/
@[expose] noncomputable def jetBBFParentRow {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × X) → (JetLeg × X) → ℂ)
    (W : X → ℝ) (s : ℝ) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := X) a pivot)
    (v : {v : Fin (r + 1) // v ≠ root}) (t : X) : ℝ :=
  let z := jetBBFParentEndpoints a h root pivot y v t
  s ^ 2 * (‖g z.1 z.2‖ * W (z.1.2 - z.2.2))

set_option backward.isDefEq.respectTransparency false in
/-- G1 bounds the actual parent row uniformly in the entire relative
child configuration, including both black/white orientations. -/
theorem jetBBFParentRow_summable {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × X) → (JetLeg × X) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (W : X → ℝ) (s B : ℝ)
    (hgs : ∀ l m, Summable (fun x => ‖g (l, x) (m, 0)‖ *
      W x))
    (hgB : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      W x) ≤ B)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := X) a pivot)
    (v : {v : Fin (r + 1) // v ≠ root}) :
    Summable (jetBBFParentRow a g W s root pivot h y v) ∧
      (∑' t, jetBBFParentRow a g W s root pivot h y v t) ≤ s ^ 2 * B := by
  let b := jetKernelOneStepParentBlackSlot a h root v
  let w := jetKernelOneStepParentWhiteSlot a h root v
  let l := jetBBFRelativeOccurrence a pivot y b
  let m := jetBBFRelativeOccurrence a pivot y w
  have hh := jetBBF_pair_row_sum g ht W B l.1 m.1 l.2 m.2
    (hgs l.1 m.1) (hgB l.1 m.1)
  let F := fun t : X => s ^ 2 *
    (‖g (l.1, l.2 + if a.owner b = v.val then t else 0)
      (m.1, m.2 + if a.owner b = v.val then 0 else t)‖ *
      W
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
theorem jetBBFParentRow_eq {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × X) → (JetLeg × X) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (W : X → ℝ) (s : ℝ) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := X) a pivot)
    (x : {x : Fin (r + 1) → X // x root = 0})
    (v : {v : Fin (r + 1) // v ≠ root}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := X)
      a root pivot).symm (y,x)).val
    let b := jetKernelOneStepParentBlackSlot a h root v
    let w := jetKernelOneStepParentWhiteSlot a h root v
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
      (fun e => e.1.2) h.1.val
    jetBBFParentRow a g W s root pivot h y v
        (x.val v.val - x.val (renormalizedAnchorParent G
          (wickSpanningTrees_isTree h.1.property).connected root v)) =
      s ^ 2 * (‖g (z b) (z w)‖ * W ((z b).2 - (z w).2)) := by
  dsimp only
  rw [jetBBFSpatialEquiv_symm_occurrence,
    jetBBFSpatialEquiv_symm_occurrence]
  let b := jetKernelOneStepParentBlackSlot a h root v
  let w := jetKernelOneStepParentWhiteSlot a h root v
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root v
  let l := jetBBFRelativeOccurrence a pivot y b
  let m := jetBBFRelativeOccurrence a pivot y w
  have hh := jetKernelOneStep_parent_slot_owners a h root v
  change (a.owner b = v.val ∧ a.owner w = P) ∨
    (a.owner b = P ∧ a.owner w = v.val) at hh
  change s ^ 2 * (‖g (l.1, l.2 + if a.owner b = v.val then x.val v.val - x.val P else 0)
      (m.1, m.2 + if a.owner b = v.val then 0 else x.val v.val - x.val P)‖ *
      W
        ((l.2 + if a.owner b = v.val then x.val v.val - x.val P else 0) -
          (m.2 + if a.owner b = v.val then 0 else x.val v.val - x.val P))) =
    s ^ 2 * (‖g (l.1, l.2 + x.val (a.owner b)) (m.1, m.2 + x.val (a.owner w))‖ *
      W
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
