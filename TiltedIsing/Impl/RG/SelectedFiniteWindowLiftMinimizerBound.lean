-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import TiltedIsing.Impl.RG.TruncatedExpectationTrees
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Displacement of a minimizing multi-leg image -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters

private theorem walk_norm_sub_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (x : V → ℝ × ℝ) {i k : V} (p : G.Walk i k) (hp : p.IsPath) :
    ‖x i - x k‖ ≤ ∑ e ∈ p.edges.toFinset,
      Sym2.lift ⟨fun a b => ‖x a - x b‖, fun _ _ => norm_sub_rev _ _⟩ e := by
  induction p with
  | nil => simp
  | @cons i j k hij p ih =>
    have hTrail := hp.isTrail.edges_nodup
    rw [SimpleGraph.Walk.edges_cons] at hTrail ⊢
    rw [List.toFinset_cons, Finset.sum_insert (fun h => (List.nodup_cons.mp hTrail).1
      (List.mem_toFinset.mp h))]
    exact (by simpa only [dist_eq_norm] using dist_triangle (x i) (x j) (x k) :
      ‖x i - x k‖ ≤ ‖x i - x j‖ + ‖x j - x k‖).trans
      (add_le_add le_rfl (ih (.mk' (List.nodup_cons.mp hp.support_nodup).2)))

private theorem norm_le_planeNorm (x : ℝ × ℝ) : ‖x‖ ≤ planeNorm x := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_fst_le_planeNorm x) (abs_snd_le_planeNorm x)

private theorem planeNorm_le_twice_norm (x : ℝ × ℝ) : planeNorm x ≤ 2 * ‖x‖ := by
  have h₁ : |x.1| ≤ ‖x‖ := by rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_left _ _
  have h₂ : |x.2| ≤ ‖x‖ := by rw [Prod.norm_def, ← Real.norm_eq_abs]; exact le_max_right _ _
  apply (Real.sqrt_le_left (by positivity)).mpr
  nlinarith only [pow_le_pow_left₀ (abs_nonneg _) h₁ 2,
    pow_le_pow_left₀ (abs_nonneg _) h₂ 2, sq_abs x.1, sq_abs x.2, sq_nonneg ‖x‖]

private theorem norm_sub_le_tree_cost_sq {f m : ℕ} [Nonempty (Fin (f+m))]
    (t : Finset (ForestPair (Fin (f+m)))) (ht : t ∈ wickSpanningTrees)
    (x : Pos f m) (i k : Slots f m) :
    ‖x i - x k‖ ≤ cost t x ^ 2 := by
  classical
  let y : Fin (f+m) → ℝ × ℝ := x ∘ finSumFinEquiv.symm
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (f+m)) => e.val.1) (fun e => e.val.2) t
  let d := Sym2.lift ⟨fun a b => ‖y a - y b‖, fun _ _ => norm_sub_rev _ _⟩
  obtain ⟨p,hp⟩ := (wickSpanningTrees_isTree ht).connected.exists_isPath
    (finSumFinEquiv i) (finSumFinEquiv k)
  have hsub : p.edges.toFinset ⊆ G.edgeFinset := fun e he =>
    SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hn (e : Sym2 (Fin (f+m))) : 0 ≤ d e := by
    induction e using Sym2.inductionOn
    change 0 ≤ ‖y _ - y _‖
    exact norm_nonneg _
  have hcost : (∑ e ∈ G.edgeFinset, d e) ≤ cost t x ^ 2 := by
    unfold G
    rw [forestEdgeSetGraph_edgeFinset, Finset.sum_image
      (fun _ _ _ _ h => forestPair_endpoints_injective h)]
    calc
      _ ≤ ∑ e ∈ t, (Real.sqrt (planeNorm (y e.val.1 - y e.val.2)))^2 := by
        apply Finset.sum_le_sum
        intro e _
        change ‖y e.val.1 - y e.val.2‖ ≤ _
        rw [Real.sq_sqrt (by unfold planeNorm; positivity)]
        exact norm_le_planeNorm _
      _ ≤ _ := Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => Real.sqrt_nonneg _)
  simpa only [y, Function.comp_apply, Equiv.symm_apply_apply] using
    (walk_norm_sub_le G y p hp).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hn e).trans hcost)

/-- Every minimizing image of the actual finite lift is controlled by the
radius of the pinned input. The bound is polynomial in field and source
degree, with no factor of the period. It holds for all tied minimizers. -/
theorem finiteWindowBest_displacement_le_of_wrappedRadius
    {f m : ℕ} (L : ℝ) (o i k : Slots f m) (x : Pos f m)
    (b : ℝ) (hb : 0 ≤ b) (hx : ∀ l, ‖x l‖ ≤ b)
    (a : Slots f m → ℤ × ℤ) (ha : a ∈ best L o x) :
    ‖moved L a x i - moved L a x k‖ ≤ 4 * (f + m : ℝ)^2 * b := by
  classical
  let : Nonempty (Fin (f+m)) := ⟨finSumFinEquiv o⟩
  obtain ⟨_, t, ht, hmin⟩ := Finset.mem_filter.mp ha
  have h0 : (fun _ => (0,0)) ∈ images o := by
    simp only [images, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product, Finset.mem_Icc]
    exact ⟨fun _ => by omega, rfl⟩
  have hMove : moved L (fun _ : Slots f m => (0,0)) x = x := by
    funext l
    simp [moved, referenceUV_imageDisplacement]
  have hmin' := hmin _ h0 t ht
  rw [hMove] at hmin'
  have hc : cost t x ≤ (f + m : ℝ) * Real.sqrt (4*b) := by
    unfold cost
    refine (Finset.sum_le_sum (g := fun _ => Real.sqrt (4*b)) fun e _ => ?_).trans ?_
    · apply Real.sqrt_le_sqrt
      refine (planeNorm_le_twice_norm _).trans ?_
      have h := (norm_sub_le _ _).trans (add_le_add (hx (finSumFinEquiv.symm e.val.1))
        (hx (finSumFinEquiv.symm e.val.2)))
      dsimp only [Function.comp_apply]
      linarith
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hcard := wickSpanningTrees_card ht
      rw [Fintype.card_fin] at hcard
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show t.card ≤ f+m by omega))
        (Real.sqrt_nonneg _)
  have hnon : 0 ≤ cost t (moved L a x) := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  refine (norm_sub_le_tree_cost_sq t ht _ i k).trans
    ((pow_le_pow_left₀ hnon (hmin'.trans hc) 2).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
