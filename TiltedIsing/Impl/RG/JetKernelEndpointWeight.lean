-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelEndpointGeometry
import Mathlib.Tactic

/-! # The source tree weight dominates the jet diameter weight

This comparison keeps the full root and label carrier;
no conservation restriction or position projection is introduced.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Euclidean integer distance in the complex plane. -/
theorem jetEndpoint_euclideanDistance (a b : ℤ × ℤ) :
    momentumNorm (((a.1 : ℝ) - b.1), ((a.2 : ℝ) - b.2)) =
      ‖(⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ) - ⟨(b.1 : ℝ), (b.2 : ℝ)⟩‖ := by
  simp [momentumNorm, Complex.norm_def, Complex.normSq_apply, pow_two]

/-- Stretched scaled edge lengths satisfy the triangle inequality. -/
theorem jetSourceEdgeLength_triangle (s : ℝ) (hs : 0 ≤ s) (a b c : ℤ × ℤ) :
    conditionalRGScaledEdgeLength s a c ≤
      conditionalRGScaledEdgeLength s a b + conditionalRGScaledEdgeLength s b c := by
  unfold conditionalRGScaledEdgeLength
  simp_rw [jetEndpoint_euclideanDistance]
  apply le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub
      (⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ) ⟨(b.1 : ℝ), (b.2 : ℝ)⟩ ⟨(c.1 : ℝ), (c.2 : ℝ)⟩) hs))
  rw [mul_add]
  have ha : 0 ≤ s * ‖(⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ) - ⟨(b.1 : ℝ), (b.2 : ℝ)⟩‖ := by positivity
  have hb : 0 ≤ s * ‖(⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) - ⟨(c.1 : ℝ), (c.2 : ℝ)⟩‖ := by positivity
  generalize s * ‖(⟨(a.1 : ℝ), (a.2 : ℝ)⟩ : ℂ) - ⟨(b.1 : ℝ), (b.2 : ℝ)⟩‖ = A at *
  generalize s * ‖(⟨(b.1 : ℝ), (b.2 : ℝ)⟩ : ℂ) - ⟨(c.1 : ℝ), (c.2 : ℝ)⟩‖ = B at *
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (add_nonneg ha hb),
    Real.sqrt_nonneg A, Real.sqrt_nonneg B, Real.sqrt_nonneg (A + B),
    mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]

/-- Any source spanning tree pays every pairwise stretched distance.
The factor two pays both orientations and is independent of degree. -/
theorem jetSourceEdgeLength_le_treeCost {n : ℕ} (s : ℝ) (hs : 0 ≤ s)
    (x : Fin n → ℤ × ℤ) (G : SimpleGraph (Fin n)) (hc : G.Connected) (i j : Fin n) :
    conditionalRGScaledEdgeLength s (x i) (x j) ≤ 2 * conditionalRGPositionTreeCost s x G := by
  rw [← jetSourceTree_directed_cost]
  apply jetFiniteGraph_distance_le_sum G hc
    (fun i j => conditionalRGScaledEdgeLength s (x i) (x j))
  · intro i j
    exact Real.sqrt_nonneg _
  · intro i
    simp [conditionalRGScaledEdgeLength, momentumNorm]
  · intro i j k
    exact jetSourceEdgeLength_triangle s hs _ _ _

/-- The source minimum-tree cost pays every pairwise stretched distance. -/
theorem jetSourceEdgeLength_le_treeLength {n : ℕ} (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s)
    (x : Fin n → ℤ × ℤ) (i j : Fin n) :
    conditionalRGScaledEdgeLength s (x i) (x j) ≤ 2 * conditionalRGPositionTreeLength s x := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨T, _, hT⟩ := (SimpleGraph.connected_top (V := Fin n)).exists_isTree_le
  let A := {r : ℝ | ∃ G : SimpleGraph (Fin n), G.IsTree ∧ r = conditionalRGPositionTreeCost s x G}
  have hA : A.Nonempty := ⟨_, T, hT, rfl⟩
  have hb : conditionalRGScaledEdgeLength s (x i) (x j) / 2 ≤ sInf A := by
    apply le_csInf hA
    intro r hr
    obtain ⟨G, hG, rfl⟩ := hr
    have hh := jetSourceEdgeLength_le_treeCost s hs x G hG.connected i j
    linarith
  change conditionalRGScaledEdgeLength s (x i) (x j) ≤ 2 * sInf A
  linarith

/-- The product-norm diameter is at most the source Euclidean diameter. -/
theorem jetPositionDiameter_le_sourceDiameter {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℤ × ℤ) : (jetPositionDiameter x : ℝ) ≤ conditionalRGTupleDiameter x := by
  have hb : BddAbove (Set.range fun ij : Fin n × Fin n =>
      momentumNorm (((x ij.1).1 : ℝ) - (x ij.2).1, ((x ij.1).2 : ℝ) - (x ij.2).2)) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hz : 0 ≤ conditionalRGTupleDiameter x := by
    apply le_trans (momentumNorm_nonneg _)
    exact le_csSup hb (Set.mem_range_self (⟨0, hn⟩, ⟨0, hn⟩))
  have hi (i j : Fin n) : ‖rgIntegerDisplacement (x i - x j)‖₊ ≤
      (⟨conditionalRGTupleDiameter x, hz⟩ : NNReal) := by
    apply NNReal.coe_le_coe.mp
    have hprod : ‖rgIntegerDisplacement (x i - x j)‖ ≤
        momentumNorm (((x i).1 : ℝ) - (x j).1, ((x i).2 : ℝ) - (x j).2) := by
      simpa [rgIntegerDisplacement, Int.cast_sub] using
        momentumProductNorm_le (rgIntegerDisplacement (x i - x j))
    exact hprod.trans (le_csSup hb (Set.mem_range_self (i, j)))
  have hh : jetPositionDiameter x ≤ (⟨conditionalRGTupleDiameter x, hz⟩ : NNReal) :=
    Finset.sup_le (fun ij _ => hi ij.1 ij.2)
  exact_mod_cast hh

/-- The exponential in the source endpoint norm dominates the actual
jet spatial weight, with constant one. -/
theorem jetPositionWeight_le_sourceTreeWeight {n : ℕ} (hn : 0 < n)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (x : Fin n → ℤ × ℤ) :
    jetPositionWeight κ s x ≤ Real.exp (2 * κ * conditionalRGPositionTreeLength s x) := by
  let u : Fin n := ⟨0, hn⟩
  obtain ⟨ij, _, he⟩ := Finset.exists_mem_eq_sup Finset.univ
    (show (Finset.univ : Finset (Fin n × Fin n)).Nonempty from ⟨(u, u), Finset.mem_univ _⟩)
      (fun ij : Fin n × Fin n => ‖rgIntegerDisplacement (x ij.1 - x ij.2)‖₊)
  have hd : Real.sqrt (s * (jetPositionDiameter x : ℝ)) ≤
      conditionalRGScaledEdgeLength s (x ij.1) (x ij.2) := by
    change Real.sqrt (s * (Finset.univ.sup _ : NNReal)) ≤ _
    rw [he]
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ hs
    simpa [rgIntegerDisplacement, Int.cast_sub] using
      momentumProductNorm_le (rgIntegerDisplacement (x ij.1 - x ij.2))
  have hh := hd.trans (jetSourceEdgeLength_le_treeLength hn s hs x ij.1 ij.2)
  apply Real.exp_le_exp.mpr
  have hh' := mul_le_mul_of_nonneg_left hh hκ
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hh'

end TiltedIsing.Impl.RG
