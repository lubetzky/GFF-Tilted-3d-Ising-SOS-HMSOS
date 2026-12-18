-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepTreeWeights
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
import Mathlib.Tactic

/-! # Rooted spatial gluing with the marked source included in its child -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- Insert the source site into the root child and the retained output.
The selected lines still connect two original field slots. The source
anchor is charged only in the marked child weight (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem jetPositionWeight_sourceAnchored_occurrences_le
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (G : SimpleGraph (Fin (r + 1))) (hc : G.Connected) (root : Fin (r + 1))
    (u : (v : {v : Fin (r + 1) // v ≠ root}) →
      Fin (d.words (renormalizedAnchorParent G hc root v)).length)
    (v : (v : {v : Fin (r + 1) // v ≠ root}) → Fin (d.words v.val).length)
    (z : Fin (q + q + n) → ℤ × ℤ) (source : ℤ × ℤ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    let field (i : Fin (r + 1)) (j : Fin (d.words i).length) := z ((d.words i).get j)
    jetPositionWeight κ s (Fin.cons source (fun i => z (Fin.natAdd (q + q) i))) ≤
      (∏ i, if i = root then jetPositionWeight κ s (Fin.cons source (field i))
        else jetPositionWeight κ s (field i)) *
      ∏ i, Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement
        (field (renormalizedAnchorParent G hc root i) (u i) - field i.val (v i))‖)) := by
  classical
  intro field
  let X (i : Fin (r + 1)) : Set (ℝ × ℝ) :=
    if i = root then
      Set.range (fun j => rgIntegerDisplacement
        ((Fin.cons source (field i) : Fin ((d.words i).length + 1) → ℤ × ℤ) j))
    else Set.range (fun j => rgIntegerDisplacement (field i j))
  have hfield (i : Fin (r + 1)) (j : Fin (d.words i).length) :
      rgIntegerDisplacement (field i j) ∈ X i := by
    by_cases hi : i = root
    · simp only [X, if_pos hi]
      exact ⟨j.succ, by simp⟩
    · simp only [X, if_neg hi]
      exact Set.mem_range_self _
  have hsource : rgIntegerDisplacement source ∈ X root := by
    simp only [X, if_pos rfl]
    exact ⟨0, by simp⟩
  let output : Fin (n + 1) → ℤ × ℤ :=
    Fin.cons source (fun i => z (Fin.natAdd (q + q) i))
  have hsub : Set.range (fun j => rgIntegerDisplacement (output j)) ⊆ ⋃ i, X i := by
    rintro _ ⟨j, rfl⟩
    apply Set.mem_iUnion.mpr
    refine Fin.cases ?_ (fun k => ?_) j
    · exact ⟨root, hsource⟩
    · let slot := d.wordSlotsEquiv.symm (Fin.natAdd (q + q) k)
      have hget : (d.words slot.1).get slot.2 = Fin.natAdd (q + q) k :=
        d.wordSlotsEquiv.apply_symm_apply _
      refine ⟨slot.1, ?_⟩
      simpa only [field, hget, output, Fin.cons_succ] using hfield slot.1 slot.2
  have hfinite (i : Fin (r + 1)) : (X i).Finite := by
    dsimp [X]
    split <;> exact Set.finite_range _
  have hd := Metric.diam_mono hsub (Set.finite_iUnion hfinite).isBounded
  rw [← jetKernelOneStep_diameter_eq_range] at hd
  have hweight := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)) hκ)
  apply hweight.trans
  have ht := jetKernelOneStep_weight_connected_tree G hc root X
    (fun i => rgIntegerDisplacement (field (renormalizedAnchorParent G hc root i) (u i)))
    (fun i => rgIntegerDisplacement (field i.val (v i)))
    (fun i => hfield _ _) (fun i => hfield _ _) κ s hκ hs
  have hdiff (a b : ℤ × ℤ) :
      rgIntegerDisplacement a - rgIntegerDisplacement b = rgIntegerDisplacement (a - b) := by
    ext <;> simp [rgIntegerDisplacement]
  simp_rw [dist_eq_norm, hdiff] at ht
  refine ht.trans_eq ?_
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = root
  · rw [if_pos hi, show X i = _ from if_pos hi, ← jetKernelOneStep_diameter_eq_range]
    rfl
  · rw [if_neg hi, show X i = _ from if_neg hi, ← jetKernelOneStep_diameter_eq_range]
    rfl

/-- The source-anchored gluing inequality in the original selected BBF
history order. The line product uses the actual black-white endpoints. -/
theorem jetPositionWeight_sourceAnchored_history_le
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ) (source : ℤ × ℤ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    jetPositionWeight κ s (Fin.cons source (fun i => z (Fin.natAdd (q + q) i))) ≤
      (∏ i, if i = root then
        jetPositionWeight κ s (Fin.cons source (fun j => z ((a.words i).get j)))
        else jetPositionWeight κ s (fun j => z ((a.words i).get j))) *
      ∏ k : Fin h.1.val.toList.length,
        jetKernelOneStepLineWeight κ s
          (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k))) -
           z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))) := by
  classical
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let hc := (wickSpanningTrees_isTree h.1.property).connected
  let I := {v : Fin (r + 1) // v ≠ root}
  let k (v : I) := jetKernelOneStepParentLineIndex h.1.val h.1.property root v
  let b (v : I) := Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val (k v)))
  let w (v : I) := Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val (k v)))
  have hslot {j : Fin (q + q + n)} {i : Fin (r + 1)} (hi : a.owner j = i) :
      ∃ t : Fin (a.words i).length, (a.words i).get t = j := by
    subst i
    exact ⟨a.wordSlot j, a.get_wordSlot j⟩
  have hslots (v : I) :
      ∃ (u : Fin (a.words (renormalizedAnchorParent G hc root v)).length)
        (t : Fin (a.words v.val).length),
        ((a.words (renormalizedAnchorParent G hc root v)).get u = b v ∧
          (a.words v.val).get t = w v) ∨
        ((a.words (renormalizedAnchorParent G hc root v)).get u = w v ∧
          (a.words v.val).get t = b v) := by
    have he :
        (a.owner (b v) = v.val ∧ a.owner (w v) = renormalizedAnchorParent G hc root v) ∨
        (a.owner (b v) = renormalizedAnchorParent G hc root v ∧ a.owner (w v) = v.val) :=
      Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints h.1.val h.1.property
        root a.blackVertex a.whiteVertex h.2 v)
    rcases he with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · obtain ⟨u, hu⟩ := hslot hw
      obtain ⟨t, ht⟩ := hslot hb
      exact ⟨u, t, Or.inr ⟨hu, ht⟩⟩
    · obtain ⟨u, hu⟩ := hslot hb
      obtain ⟨t, ht⟩ := hslot hw
      exact ⟨u, t, Or.inl ⟨hu, ht⟩⟩
  choose u t ht using hslots
  have hglue := jetPositionWeight_sourceAnchored_occurrences_le a G hc root u t z source κ s hκ hs
  dsimp only at hglue
  refine hglue.trans_eq (congrArg (_ * ·) ?_)
  calc
    _ = ∏ v : I, jetKernelOneStepLineWeight κ s (z (b v) - z (w v)) := by
      apply Finset.prod_congr rfl
      intro v _
      rcases ht v with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
        rfl
      · rw [hu, hv]
        change jetKernelOneStepLineWeight κ s (z (w v) - z (b v)) = _
        rw [← neg_sub, jetKernelOneStepLineWeight_neg]
    _ = _ := Equiv.prod_comp (jetKernelOneStepParentLineIndex h.1.val h.1.property root)
      (fun j => jetKernelOneStepLineWeight κ s
        (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))) -
         z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))))

/-- In pivot coordinates the source anchor remains only in the marked
child. The powers of the area scale then agree with the existing
parent-row identity for the unmarked weights. -/
theorem jetKernelOneStep_scaled_sourceAnchored_weight_gluing {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (x : {x : Fin (r + 1) → ℤ × ℤ // x root = 0}) (source : ℤ × ℤ) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y,x)).val
    (s ^ 2)⁻¹ * jetPositionWeight κ s (Fin.cons source (fun i => (z (Fin.natAdd (q + q) i)).2)) ≤
      (∏ i, (s ^ 2)⁻¹ * (if i = root then
        jetPositionWeight κ s (Fin.cons source (fun j => ((y i).val j).2))
        else jetPositionWeight κ s (fun j => ((y i).val j).2))) *
        jetKernelOneStepHistoryLineWeight a κ s h z := by
  dsimp only
  let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
    a root pivot).symm (y,x)).val
  have hh := jetPositionWeight_sourceAnchored_history_le a h root (fun j => (z j).2)
    source κ s hκ hs.le
  have hw (i : Fin (r + 1)) :
      (if i = root then
        jetPositionWeight κ s (Fin.cons source (fun j => (z ((a.words i).get j)).2))
        else jetPositionWeight κ s (fun j => (z ((a.words i).get j)).2)) =
      (if i = root then
        jetPositionWeight κ s (Fin.cons source (fun j => ((y i).val j).2))
        else jetPositionWeight κ s (fun j => ((y i).val j).2)) := by
    dsimp only [z]
    simp_rw [jetKernelOneStepSpatialEquiv_symm_word]
    by_cases hi : i = root
    · subst i
      simp only [if_pos, x.property, add_zero]
    · simp [hi, jetPositionWeight, jetPositionDiameter_translate]
  simp_rw [hw] at hh
  apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (sq_nonneg s))).trans_eq
  simp only [jetKernelOneStepHistoryLineWeight, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hscale : ((s ^ 2)⁻¹) ^ (r + 1) * (s ^ 2) ^ r = (s ^ 2)⁻¹ := by
    rw [pow_succ, mul_right_comm, ← mul_pow, inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_pow, one_mul]
  rw [mul_mul_mul_comm, hscale]

end TiltedIsing.Impl.RG
