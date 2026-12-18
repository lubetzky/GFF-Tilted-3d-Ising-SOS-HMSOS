-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPhysicalEndpoints
public import TiltedIsing.Impl.RG.FirstTreesEndpointMajorant
public import TiltedIsing.Impl.RG.FirstTreesParentBound
import Mathlib.Tactic

/-! # The finite endpoint tree sum on physical input supports

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The actual covariance endpoint sums are dominated
by support edges. Recovering each Wick edge set from its rooted
parent edges identifies its product with the product used by the
global labelled support series.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Symmetry of support attachment sums for a symmetric kernel. -/
theorem firstTreeSupportEdge_symm {X : Type*} (k : X → X → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x) (S T : Finset X) :
    firstTreeSupportEdge k S T = firstTreeSupportEdge k T S := by
  unfold firstTreeSupportEdge
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  exact hk y x

/-- A physical support-edge weight on an unordered pair of inputs. -/
@[expose] noncomputable def firstTreeSupportSymEdge {V X : Type*}
    (k : X → X → ℝ≥0∞) (hk : ∀ x y, k x y = k y x)
    (support : V → Finset X) (e : Sym2 V) : ℝ≥0∞ :=
  Sym2.lift ⟨fun u v => firstTreeSupportEdge k (support u) (support v),
    fun u v => firstTreeSupportEdge_symm k hk _ _⟩ e

/-- The original unordered Wick tree product equals its rooted
parent-edge product. All edges are used exactly once. -/
theorem firstTreeWick_support_product {X : Type*} {r : ℕ}
    (S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees})
    (k : X → X → ℝ≥0∞) (hk : ∀ x y, k x y = k y x)
    (support : Fin (r+1) → Finset X) :
    (∏ e ∈ S.val, firstTreeSupportEdge k (support e.1.1) (support e.1.2)) =
      ∏ j : Fin r, firstTreeSupportEdge k
        (support (firstTreeLabelledParent S j)) (support j.succ) := by
  let F := firstTreeSupportSymEdge k hk support
  calc
    _ = ∏ e ∈ (firstTreeWickGraph S.val).edgeFinset, F e := by
      change _ = ∏ e ∈ (forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1)
        (fun e => e.1.2) S.val).edgeFinset, F e
      rw [forestEdgeSetGraph_edgeFinset,
        Finset.prod_image (fun a _ b _ h => forestPair_endpoints_injective h)]
      rfl
    _ = ∏ j : Fin r, F s(j.succ, firstTreeLabelledParent S j) := by
      rw [← firstTreeLabelledParent_edges S,
        Finset.prod_image (fun a _ b _ h => firstTreeLabelledParent_edge_injective S h)]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j hj
      exact firstTreeSupportEdge_symm k hk _ _

/-- Scalar multiplication of the propagator multiplies the support
attachment weight by the same scalar. -/
theorem firstTreeSupportEdge_smul {X : Type*} (c : ℝ≥0∞)
    (k : X → X → ℝ≥0∞) (S T : Finset X) :
    firstTreeSupportEdge (fun x y => c*k x y) S T = c*firstTreeSupportEdge k S T := by
  simp only [firstTreeSupportEdge, Finset.mul_sum]

/-- The endpoint-relaxed tree sum of the actual covariance matrix is
bounded by physical support edges. The two possible orientations are
paid by multiplying the common kernel by two. -/
theorem firstTreeEndpointSum_le_supportProducts {X : Type*} {r q : ℕ}
    (b w : Fin q → Fin (r+1)) (C : Matrix (Fin q) (Fin q) ℂ)
    (black white : Fin q → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
    (hb : Function.Injective (fun i => (b i,black i)))
    (hw : Function.Injective (fun j => (w j,white j)))
    (hblack : ∀ i, black i ∈ support (b i)) (hwhite : ∀ j, white j ∈ support (w j))
    (hC : ∀ i j, ENNReal.ofReal ‖C i j‖ ≤ k (black i) (white j)) :
    ENNReal.ofReal (firstTreeEndpointSum b w C) ≤
      ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
          (support (firstTreeLabelledParent S j)) (support j.succ) := by
  unfold firstTreeEndpointSum
  simp only [Finset.prod_map_toList]
  rw [ENNReal.ofReal_sum_of_nonneg (fun S hS =>
    Finset.prod_nonneg (fun e he => firstTreeEdgeWeight_nonneg e b w C))]
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_le_sum
  intro S hS
  rw [← firstTreeWick_support_product S (fun x y => 2*k x y)
    (fun x y => by rw [hsymm x y]) support]
  rw [ENNReal.ofReal_prod_of_nonneg (fun e he => firstTreeEdgeWeight_nonneg e b w C)]
  apply Finset.prod_le_prod'
  intro e he
  rw [firstTreeSupportEdge_smul]
  exact firstTreeEdgeWeight_le_support e b w C black white support k hsymm hb hw hblack hwhite hC

end TiltedIsing.Impl.RG
