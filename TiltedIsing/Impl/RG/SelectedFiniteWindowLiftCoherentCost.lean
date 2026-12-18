-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftCoherentCandidate
public import TiltedIsing.Impl.RG.SelectedFiniteWindowLabelledSteinerCost
import all TiltedIsing.Impl.RG.SelectedFiniteWindowLiftMinimizerBound
import Mathlib.Tactic

/-! # Uniform cost of all minimizing images -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters
open scoped BigOperators

/-- Every minimizing assignment has a witnessing tree whose cost is
bounded by four times the torus Steiner length, uniformly in the degree
and the period. The comparison uses a coherent competitor on the same
finite image carrier. -/
theorem finiteWindowBest_cost_le_torusSteinerLength
    {f m : ℕ} (L : ℝ) [Fact (0 < L)] (o : Slots f m) (x : Pos f m)
    (ho : x o = 0) (hx : ∀ i, ‖x i‖ ≤ L / 2)
    (a : Slots f m → ℤ × ℤ) (ha : a ∈ best L o x) :
    ∃ t ∈ wickSpanningTrees, cost t (moved L a x) ≤
      4 * referenceUV_steinerLength
        (Finset.univ.image fun i => referenceUV_toSquareTorus L (x i)) := by
  classical
  let : Nonempty (Fin (f + m)) := ⟨finSumFinEquiv o⟩
  let p : Fin (f + m) → ReferenceUVSquareTorus L :=
    fun i => referenceUV_toSquareTorus L (x (finSumFinEquiv.symm i))
  let X := Finset.univ.image fun i => referenceUV_toSquareTorus L (x i)
  have hX : Finset.univ.image p = X := by
    ext z
    simp only [X, p, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨finSumFinEquiv.symm i, hi⟩,
      fun ⟨i, hi⟩ => ⟨finSumFinEquiv i, by simpa only [Equiv.symm_apply_apply] using hi⟩⟩
  obtain ⟨_, t, ht, hmin⟩ := Finset.mem_filter.mp ha
  refine ⟨t, ht, ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u, hu, hcost⟩ := finiteWindow_exists_labelledTree_cost_lt p (ε / 2) (half_pos hε)
  rw [hX] at hcost
  obtain ⟨b, hb, hedge⟩ := finiteWindow_exists_coherentImage_of_spanningTree L o x ho hx u hu
  have hcompare : cost u (moved L b x) ≤ 2 * ∑ e ∈ u, Real.sqrt (dist (p e.val.1) (p e.val.2)) := by
    unfold cost
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    dsimp only [Function.comp_apply]
    calc
      _ ≤ Real.sqrt (2 * dist (p e.val.1) (p e.val.2)) := by
        apply Real.sqrt_le_sqrt
        refine (planeNorm_le_twice_norm _).trans_eq ?_
        rw [← dist_eq_norm]
        exact congrArg (2 * ·) (hedge e he)
      _ ≤ 2 * Real.sqrt (dist (p e.val.1) (p e.val.2)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_right
          ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num)) (Real.sqrt_nonneg _)
  exact (hmin b hb u hu).trans (hcompare.trans (by linarith only [hcost]))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
