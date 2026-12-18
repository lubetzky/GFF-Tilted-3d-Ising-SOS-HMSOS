-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepNormData
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
public import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
import Mathlib.Tactic

/-!
# Primitive spatial data on the unchanged lattice
 The spatial measure factor is placed in each
child weight as `s⁻²`, and in each tree row as `s²`. Thus the output
weight is `s⁻²` times its actual diameter weight, independently of arity.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The lattice weight of a single actual line. -/
@[expose] noncomputable def jetKernelOneStepLineWeight (κ s : ℝ)
    (x : ℤ × ℤ) : ℝ :=
  Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement x‖))

/-- Reversing an actual line preserves its weight. -/
theorem jetKernelOneStepLineWeight_neg (κ s : ℝ) (x : ℤ × ℤ) :
    jetKernelOneStepLineWeight κ s (-x) = jetKernelOneStepLineWeight κ s x := by
  have h : rgIntegerDisplacement (-x) = -rgIntegerDisplacement x := by
    ext <;> simp [rgIntegerDisplacement]
  simp only [jetKernelOneStepLineWeight, h, norm_neg]

/-- Primitive (G1) is unchanged by the two actual endpoint offsets and
by either orientation of the parent line. The counting measure remains
the original lattice measure. -/
theorem jetKernelOneStep_pair_row_sum
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s B : ℝ) (a b : JetLeg) (u v : ℤ × ℤ)
    (hgs : Summable (fun x => ‖g (a, x) (b, 0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgB : (∑' x, ‖g (a, x) (b, 0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ B) :
    (Summable (fun x => ‖g (a, u + x) (b, v)‖ *
      jetKernelOneStepLineWeight κ s (u + x - v)) ∧
      (∑' x, ‖g (a, u + x) (b, v)‖ *
        jetKernelOneStepLineWeight κ s (u + x - v)) ≤ B) ∧
    (Summable (fun x => ‖g (a, u) (b, v + x)‖ *
      jetKernelOneStepLineWeight κ s (u - (v + x))) ∧
      (∑' x, ‖g (a, u) (b, v + x)‖ *
        jetKernelOneStepLineWeight κ s (u - (v + x))) ≤ B) := by
  have he (x y : ℤ × ℤ) : g (a, x) (b, y) = g (a, x - y) (b, 0) := by
    simpa only [add_neg_cancel, ← sub_eq_add_neg] using
      (ht (-y) (a, x) (b, y)).symm
  let F := fun x => ‖g (a, x) (b, 0)‖ * jetKernelOneStepLineWeight κ s x
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := (Equiv.addLeft u).trans (Equiv.addRight (-v))
  let e' : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
    (Equiv.addLeft v).trans ((Equiv.neg (ℤ × ℤ)).trans (Equiv.addLeft u))
  have h₁ : (fun x => ‖g (a, u + x) (b, v)‖ *
      jetKernelOneStepLineWeight κ s (u + x - v)) = F ∘ e := by
    funext x
    rw [he]
    rfl
  have h₂ : (fun x => ‖g (a, u) (b, v + x)‖ *
      jetKernelOneStepLineWeight κ s (u - (v + x))) = F ∘ e' := by
    funext x
    rw [he]
    rfl
  rw [h₁, h₂]
  exact ⟨⟨e.summable_iff.mpr hgs, (e.tsum_eq F).trans_le hgB⟩,
    ⟨e'.summable_iff.mpr hgs, (e'.tsum_eq F).trans_le hgB⟩⟩

/-- The endpoint of each occurrence belongs to its actual owner's
complete child cluster. This also covers coincident positions. -/
theorem jetKernelOneStep_occurrence_mem_cluster {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N) (z : Fin N → ℤ × ℤ) (j : Fin N) :
    rgIntegerDisplacement (z j) ∈ Set.range (fun k : Fin (a.words (a.owner j)).length =>
      rgIntegerDisplacement (z ((a.words (a.owner j)).get k))) :=
  ⟨a.wordSlot j, congrArg (fun j => rgIntegerDisplacement (z j)) (a.get_wordSlot j)⟩

/-- W1–W2 in the original signed BBF history order. Each line endpoint
is its actual selected occurrence, rather than a chosen child anchor. -/
theorem jetKernelOneStep_weight_history {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    jetPositionWeight κ s (fun i => z (Fin.natAdd (q + q) i)) ≤
      (∏ i, jetPositionWeight κ s (fun j => z ((a.words i).get j))) *
        ∏ k : Fin h.1.val.toList.length,
          jetKernelOneStepLineWeight κ s
            (z (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val k))) -
            z (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))) := by
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let hc := (wickSpanningTrees_isTree h.1.property).connected
  let I := {v : Fin (r + 1) // v ≠ root}
  let k (v : I) := jetKernelOneStepParentLineIndex h.1.val h.1.property root v
  let b (v : I) := Fin.castAdd n (Fin.castAdd q
    (jetKernelOneStepHistoryBlackEmbedding h.2.val (k v)))
  let w (v : I) := Fin.castAdd n (Fin.natAdd q
    (jetKernelOneStepHistoryWhiteEmbedding h.2.val (k v)))
  have he (v : I) :
      (a.owner (b v) = v.val ∧ a.owner (w v) = renormalizedAnchorParent G hc root v) ∨
      (a.owner (b v) = renormalizedAnchorParent G hc root v ∧ a.owner (w v) = v.val) := by
    exact Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints h.1.val h.1.property
      root a.blackVertex a.whiteVertex h.2 v)
  let X (i : Fin (r + 1)) := Set.range (fun j : Fin (a.words i).length =>
    rgIntegerDisplacement (z ((a.words i).get j)))
  let A (v : I) := if a.owner (b v) = v.val then
    rgIntegerDisplacement (z (w v)) else rgIntegerDisplacement (z (b v))
  let B (v : I) := if a.owner (b v) = v.val then
    rgIntegerDisplacement (z (b v)) else rgIntegerDisplacement (z (w v))
  have hA (v : I) : A v ∈ X (renormalizedAnchorParent G hc root v) := by
    rcases he v with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [A]
      rw [if_pos hb]
      have hm := jetKernelOneStep_occurrence_mem_cluster a z (w v)
      rw [hw] at hm
      exact hm
    · have hne : a.owner (b v) ≠ v.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root v).ne.symm
      dsimp only [A]
      rw [if_neg hne]
      have hm := jetKernelOneStep_occurrence_mem_cluster a z (b v)
      rw [hb] at hm
      exact hm
  have hB (v : I) : B v ∈ X v.val := by
    rcases he v with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [B]
      rw [if_pos hb]
      have hm := jetKernelOneStep_occurrence_mem_cluster a z (b v)
      rw [hb] at hm
      exact hm
    · have hne : a.owner (b v) ≠ v.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root v).ne.symm
      dsimp only [B]
      rw [if_neg hne]
      have hm := jetKernelOneStep_occurrence_mem_cluster a z (w v)
      rw [hw] at hm
      exact hm
  have hsub : Set.range (fun j : Fin n => rgIntegerDisplacement (z (Fin.natAdd (q + q) j))) ⊆
      ⋃ i, X i := by
    rintro _ ⟨j, rfl⟩
    exact Set.mem_iUnion.mpr ⟨a.owner _, jetKernelOneStep_occurrence_mem_cluster a z _⟩
  have hd := Metric.diam_mono hsub
    (Set.finite_iUnion (fun i => Set.finite_range _)).isBounded
  rw [← jetKernelOneStep_diameter_eq_range] at hd
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)) hκ)
  apply hm.trans
  have ht := jetKernelOneStep_weight_connected_tree G hc root X A B hA hB κ s hκ hs
  have hdist (v : I) : dist (A v) (B v) =
      ‖rgIntegerDisplacement (z (b v) - z (w v))‖ := by
    have hdif (x y : ℤ × ℤ) : rgIntegerDisplacement (x - y) =
        rgIntegerDisplacement x - rgIntegerDisplacement y := by
      ext <;> simp [rgIntegerDisplacement]
    dsimp only [A, B]
    split_ifs
    · rw [dist_comm, dist_eq_norm, hdif]
    · rw [dist_eq_norm, hdif]
  dsimp only [X] at ht
  simp_rw [← jetKernelOneStep_diameter_eq_range, hdist] at ht
  convert ht using 1
  congr 1
  exact (Equiv.prod_comp (jetKernelOneStepParentLineIndex h.1.val h.1.property root)
    (fun j => jetKernelOneStepLineWeight κ s
      (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))) -
        z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))))).symm

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelOneStepLineWeight_neg`

```lean
theorem jetKernelOneStepLineWeight_neg (κ s: ℝ) (x: ℤ × ℤ):
 jetKernelOneStepLineWeight κ s (-x) = jetKernelOneStepLineWeight κ s x
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `jetKernelOneStep_pair_row_sum`

```lean
theorem jetKernelOneStep_pair_row_sum
 (g: (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
 (ht: ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
 (κ s B: ℝ) (a b: JetLeg) (u v: ℤ × ℤ)
 (hgs: Summable (fun x => ‖g (a, x) (b, 0)‖ *
 jetKernelOneStepLineWeight κ s x))
 (hgB: (∑' x, ‖g (a, x) (b, 0)‖ *
 jetKernelOneStepLineWeight κ s x) ≤ B):
 (Summable (fun x => ‖g (a, u + x) (b, v)‖ *
 jetKernelOneStepLineWeight κ s (u + x - v)) ∧
 (∑' x, ‖g (a, u + x) (b, v)‖ *
 jetKernelOneStepLineWeight κ s (u + x - v)) ≤ B) ∧
 (Summable (fun x => ‖g (a, u) (b, v + x)‖ *
 jetKernelOneStepLineWeight κ s (u - (v + x))) ∧
 (∑' x, ‖g (a, u) (b, v + x)‖ *
 jetKernelOneStepLineWeight κ s (u - (v + x))) ≤ B)
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 

### `jetKernelOneStep_occurrence_mem_cluster`

```lean
theorem jetKernelOneStep_occurrence_mem_cluster {r N: ℕ}
 (a: GaussianOccurrenceFamily (Fin r) N) (z: Fin N → ℤ × ℤ) (j: Fin N):
 rgIntegerDisplacement (z j) ∈ Set.range (fun k: Fin (a.words (a.owner j)).length =>
 rgIntegerDisplacement (z ((a.words (a.owner j)).get k))) :=
 ⟨a.wordSlot j, congrArg (fun j => rgIntegerDisplacement (z j)) (a.get_wordSlot j)⟩

/-- W1–W2 in the original signed BBF history order. Each line endpoint
is its actual selected occurrence, rather than a chosen child anchor. -/
theorem jetKernelOneStep_weight_history {r q n: ℕ}
 (a: GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
 (h: JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
 (root: Fin (r + 1)) (z: Fin (q + q + n) → ℤ × ℤ)
 (κ s: ℝ) (hκ : 0 ≤ κ) (hs: 0 ≤ s):
 jetPositionWeight κ s (fun i => z (Fin.natAdd (q + q) i)) ≤
 (∏ i, jetPositionWeight κ s (fun j => z ((a.words i).get j))) *
 ∏ k: Fin h.1.val.toList.length,
 jetKernelOneStepLineWeight κ s
 (z (Fin.castAdd n (Fin.castAdd q
 (jetKernelOneStepHistoryBlackEmbedding h.2.val k))) -
 z (Fin.castAdd n (Fin.natAdd q
 (jetKernelOneStepHistoryWhiteEmbedding h.2.val k))))
```

All displayed binders are helper quantifiers or primitive hypotheses, in
their displayed order. The conclusion is the proposition after the final
binder. 
-/
