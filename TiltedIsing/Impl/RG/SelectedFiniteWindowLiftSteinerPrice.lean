-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftCoherentCost
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import all TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import all TiltedIsing.Impl.RG.SelectedFiniteWindowLiftMinimizerBound
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Steiner weight on the actual minimizing images -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open scoped ENNReal BigOperators

private theorem planeLength_le_cost {f m : ℕ} (o : Slots f m) (x : Pos f m)
    (t : Finset (ForestPair (Fin (f + m)))) (ht : t ∈ wickSpanningTrees) :
    referenceUV_steinerLength (Finset.univ.image x) ≤ cost t x := by
  classical
  let : Nonempty (Fin (f + m)) := ⟨finSumFinEquiv o⟩
  let p : Fin (f + m) → ℝ × ℝ := x ∘ finSumFinEquiv.symm
  let := PseudoMetricSpace.induced p inferInstance
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (f + m)) => e.val.1)
    (fun e => e.val.2) t
  let Y : Finset (Fin (f + m)) := Finset.univ
  let e : Fin (f + m) ≃ {i // i ∈ Y} :=
    ⟨fun i => ⟨i, Finset.mem_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  let T := G.map e.toEmbedding
  have hT : T.IsTree := (SimpleGraph.Iso.map e G).isTree_iff.mp (wickSpanningTrees_isTree ht)
  obtain ⟨U, hU, hc⟩ := steinerTreeCost_image_le p (fun _ _ => le_rfl) Y hT
  have hX : Y.image p = Finset.univ.image x := by
    ext z
    simp only [Y, p, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨finSumFinEquiv.symm i, hi⟩,
      fun ⟨i, hi⟩ => ⟨finSumFinEquiv i, by simpa only [Equiv.symm_apply_apply] using hi⟩⟩
  rw [← hX]
  refine ((csInf_le (steinerCosts_bddBelow _) ⟨_, le_rfl, U, hU, rfl⟩).trans hc).trans ?_
  have hEdge : treeEdges Y T = G.edgeFinset.map e.toEmbedding.sym2Map := by
    apply Finset.coe_injective
    rw [coe_treeEdges, Finset.coe_map, SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_map]
  rw [referenceUV_steinerTreeCost, hEdge, Finset.sum_map]
  unfold G
  rw [forestEdgeSetGraph_edgeFinset,
    Finset.sum_image (fun _ _ _ _ h => forestPair_endpoints_injective h)]
  unfold cost
  apply Finset.sum_le_sum
  intro a _
  change Real.sqrt ‖p a.val.1 - p a.val.2‖ ≤ _
  exact Real.sqrt_le_sqrt (norm_le_planeNorm _)

private theorem steinerWeight_le_of_length_le_four {G H : Type*}
    [PseudoMetricSpace G] [PseudoMetricSpace H] (κ : ℝ) (hκ : 0 < κ)
    (X : Finset G) (Y : Finset H) (hY : Y.Nonempty)
    (h : referenceUV_steinerLength X ≤ 4 * referenceUV_steinerLength Y) :
    referenceUV_steinerWeight (κ / 8) X ≤
      (2 + 12288 / κ^4) * referenceUV_steinerWeight κ Y := by
  let ℓ := referenceUV_steinerLength Y
  have hℓ : 0 ≤ ℓ := referenceUV_steinerLength_nonneg _ hY
  have hd : Metric.diam (X : Set G) ≤ (4 * ℓ)^2 := by
    apply Metric.diam_le_of_forall_dist_le (sq_nonneg _)
    intro a ha b hb
    rw [← Real.sq_sqrt (dist_nonneg (x := a) (y := b))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((referenceUV_sqrt_dist_le_steinerLength ha hb).trans h) 2
  have hExp : ℓ^4 ≤ (24 / κ^4) * Real.exp (κ * ℓ) := by
    have hh := Real.pow_div_factorial_le_exp (x := κ * ℓ) (mul_nonneg hκ.le hℓ) 4
    have hk : 0 < κ^4 := pow_pos hκ _
    have hpow := (div_le_iff₀ (by norm_num : (0 : ℝ) < (4 : ℕ).factorial)).mp hh
    norm_num only [Nat.factorial] at hpow
    rw [mul_pow] at hpow
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hk).mpr (by simpa only [mul_comm] using hpow)
  have hPoly : (1 + Metric.diam (X : Set G))^2 ≤ (2 + 12288 / κ^4) * Real.exp (κ * ℓ) := by
    calc
      _ ≤ (1 + (4 * ℓ)^2)^2 := pow_le_pow_left₀ (by positivity) (by linarith only [hd]) _
      _ ≤ 2 + 512 * ℓ^4 := by nlinarith only [sq_nonneg (1 - 16 * ℓ^2)]
      _ ≤ 2 * Real.exp (κ * ℓ) + 512 * ((24 / κ^4) * Real.exp (κ * ℓ)) :=
        add_le_add (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hκ.le hℓ)) (by norm_num : (0:ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left hExp (by norm_num))
      _ = _ := by ring
  have hE : 2 * (κ / 8) * referenceUV_steinerLength X ≤ κ * ℓ := by
    calc
      _ ≤ 2 * (κ / 8) * (4 * ℓ) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  unfold referenceUV_steinerWeight
  calc
    _ ≤ ((2 + 12288 / κ^4) * Real.exp (κ * ℓ)) * Real.exp (κ * ℓ) :=
      mul_le_mul hPoly (Real.exp_le_exp.mpr hE) (Real.exp_nonneg _) (by positivity)
    _ = (2 + 12288 / κ^4) * Real.exp (2 * κ * ℓ) := by
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
      have hYdiam : 1 ≤ (1 + Metric.diam (Y : Set H))^2 :=
        one_le_pow₀ (le_add_of_nonneg_right Metric.diam_nonneg)
      exact mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hYdiam (Real.exp_nonneg _))
        (by positivity)

/-- The minimizing planar image inherits a positive Steiner exponent
from the original torus tuple. The constant and exponent loss are
independent of the number of slots and of the physical period. -/
theorem finiteWindowBest_planarSteinerWeight_le_torus
    {f m : ℕ} (L : ℝ) [Fact (0 < L)] (o : Slots f m) (x : Pos f m)
    (ho : x o = 0) (hx : ∀ i, ‖x i‖ ≤ L / 2)
    (a : Slots f m → ℤ × ℤ) (ha : a ∈ best L o x) (κ : ℝ) (hκ : 0 < κ) :
    referencePlanar_steinerWeight (κ / 8) (moved L a x) ≤
      ENNReal.ofReal (2 + 12288 / κ^4) * referenceUV_torusSteinerWeight L κ x := by
  classical
  let : Nonempty (Slots f m) := ⟨o⟩
  obtain ⟨t, ht, hcost⟩ := finiteWindowBest_cost_le_torusSteinerLength L o x ho hx a ha
  unfold referencePlanar_steinerWeight referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (steinerWeight_le_of_length_le_four κ hκ _ _
    (Finset.univ_nonempty.image _) ((planeLength_le_cost o _ t ht).trans hcost))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
