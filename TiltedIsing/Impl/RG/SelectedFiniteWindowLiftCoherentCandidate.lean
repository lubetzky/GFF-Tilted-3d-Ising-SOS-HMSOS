-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLift
import TiltedIsing.Impl.RG.TruncatedExpectationTrees
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledTreeLift
import Mathlib.Tactic

/-! # Coherent representatives in the finite window image set -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1

private theorem imageIndex_bound (L : ℝ) [Fact (0 < L)] (n : ℕ)
    (x y : ℝ) {k : ℤ} (hx : |x| ≤ L / 2)
    (hy : |y| ≤ (n - 1 : ℝ) * (L / 2)) (he : y = x + L * (k : ℝ)) :
    k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  have hL : 0 < L := Fact.out
  have hpos := (abs_le.mp hx)
  have hpos' := (abs_le.mp hy)
  have hprod : -(n : ℝ) * L ≤ L * (k : ℝ) ∧ L * (k : ℝ) ≤ (n : ℝ) * L := by
    constructor <;> nlinarith only [hpos.1, hpos.2, hpos'.1, hpos'.2, he,
      mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hL.le]
  rw [Finset.mem_Icc]
  constructor
  · have h : -(n : ℝ) ≤ (k : ℝ) :=
      le_of_mul_le_mul_left (by rw [mul_comm L (-(n : ℝ))]; exact hprod.1) hL
    exact_mod_cast h
  · have h : (k : ℝ) ≤ (n : ℝ) :=
      le_of_mul_le_mul_left (by rw [mul_comm L (n : ℝ)]; exact hprod.2) hL
    exact_mod_cast h

/-- Edgewise shortest representatives of any labelled spanning tree lie
in the image set used by the signed minimizing lift. Repeated quotient
positions are permitted. -/
theorem finiteWindow_exists_coherentImage_of_spanningTree
    {f m : ℕ} (L : ℝ) [Fact (0 < L)] (o : Slots f m) (x : Pos f m)
    (ho : x o = 0) (hx : ∀ i, ‖x i‖ ≤ L / 2)
    (t : Finset (ForestPair (Fin (f + m)))) (ht : t ∈ wickSpanningTrees) :
    ∃ a ∈ images o, ∀ e ∈ t,
      let i := finSumFinEquiv.symm e.val.1
      let j := finSumFinEquiv.symm e.val.2
      dist (moved L a x i) (moved L a x j) =
        dist (referenceUV_toSquareTorus L (x i)) (referenceUV_toSquareTorus L (x j)) := by
  classical
  let : Nonempty (Fin (f + m)) := ⟨finSumFinEquiv o⟩
  let p : Fin (f + m) → ReferenceUVSquareTorus L :=
    fun i => referenceUV_toSquareTorus L (x (finSumFinEquiv.symm i))
  let r : Fin (f + m) := finSumFinEquiv o
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (f + m)) => e.val.1)
    (fun e => e.val.2) t
  have hG : G.IsTree := wickSpanningTrees_isTree ht
  obtain ⟨y, hy, hq, he⟩ := exists_ordinarySteinerTree_lift L G hG p r
  have hL : 0 < L := Fact.out
  have hR : ∀ u v, dist (p u) (p v) ≤ L / 2 := by
    intro u v
    rw [dist_eq_norm, ← referenceUV_squareCellLift_norm L hL]
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      referenceUV_squareCellLift_mem_closedBall L (p u - p v)
  have hPath {u v : Fin (f + m)} (w : G.Walk u v) :
      dist (y u) (y v) ≤ (w.length : ℝ) * (L / 2) := by
    induction w with
    | nil => simp
    | @cons u k v h w ih =>
      rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (dist_triangle _ (y k) _).trans (add_le_add (by rw [he _ _ h]; exact hR _ _) ih)
        |>.trans_eq (add_comm _ _)
  have hY (i : Slots f m) : ‖y (finSumFinEquiv i)‖ ≤ (f + m - 1 : ℝ) * (L / 2) := by
    obtain ⟨w, hw⟩ := hG.connected.exists_isPath (finSumFinEquiv i) r
    have hlen : (w.length : ℝ) + 1 ≤ (f : ℝ) + m := by
      have h := hw.length_lt
      rw [Fintype.card_fin] at h
      exact_mod_cast (show w.length + 1 ≤ f + m from h)
    have h := hPath w
    rw [hy, dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hlen]) (half_pos hL).le)
  let a (i : Slots f m) := referenceUV_liftImageIndex L (x i) (y (finSumFinEquiv i))
  have ha (i : Slots f m) : y (finSumFinEquiv i) = moved L a x i := by
    apply referenceUV_add_image_of_quotient_eq
    rw [hq]
    simp only [p, r, Equiv.symm_apply_apply, ho]
    rw [show referenceUV_toSquareTorus L (0 : ℝ × ℝ) = 0 from rfl, sub_zero]
  have haRoot : a o = 0 := by
    change referenceUV_liftImageIndex L (x o) (y r) = 0
    rw [ho, hy]
    simp [referenceUV_liftImageIndex]
  refine ⟨a, ?_, ?_⟩
  · simp only [images, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product]
    refine ⟨fun i => ?_, haRoot⟩
    have h₁ := congrArg Prod.fst (ha i)
    have h₂ := congrArg Prod.snd (ha i)
    have hy' : ‖y (finSumFinEquiv i)‖ ≤ ((f + m : ℕ) - 1 : ℝ) * (L / 2) := by
      simpa only [Nat.cast_add] using hY i
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hy'
    have hx' := hx i
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hx'
    exact ⟨imageIndex_bound L (f + m) _ _ hx'.1 hy'.1 h₁,
      imageIndex_bound L (f + m) _ _ hx'.2 hy'.2 h₂⟩
  · intro e he'
    simp only [← ha, Equiv.apply_symm_apply]
    apply he
    change s(e.val.1, e.val.2) ∈ G.edgeSet
    apply SimpleGraph.mem_edgeFinset.mp
    change s(e.val.1, e.val.2) ∈ (forestEdgeSetGraph _ _ t).edgeFinset
    rw [forestEdgeSetGraph_edgeFinset]
    exact Finset.mem_image_of_mem _ he'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
