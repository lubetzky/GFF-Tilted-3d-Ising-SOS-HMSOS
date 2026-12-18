-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepGraphFields
import Mathlib.Tactic

/-! # Original physical interaction equals the matching adapter insertion

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. This comparison is before exponentiation. The
admissible coefficients are never replaced by matching-identification
hypotheses.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-- Auxiliary inclusion retains the entire dual paired monomial. -/
theorem firstBulkAugmentPattern_dual_monomial {n : ℕ} (G : FiniteBipartiteGraph n)
    (P : BipartitePattern G) (K A : Fin (n+n) × Fin (n+n) → ℂ) :
    ExteriorAlgebra.map (firstBulkDualGeneratorMap (n+n))
      (bipartitePatternGrassmannMonomial K A (firstBulkAugmentPattern G P)) =
      (∏ e ∈ P.val, K (augmentedWindowEdge e) * Complex.exp (A (augmentedWindowEdge e))) •
        (P.val.toList.map (fun e => pair (windowIndex n e.2) (windowIndex n e.1))).prod := by
  simp only [bipartitePatternGrassmannMonomial,map_smul,map_list_prod,List.map_map,
    Function.comp_def,firstBulkDualGeneratorMap_pair]
  change (∏ e ∈ P.val.image augmentedWindowEdge, bipartiteSourceWeight K A e) •
      ((P.val.image augmentedWindowEdge).toList.map (fun e => pair e.2 e.1)).prod = _
  rw [Finset.prod_image augmentedWindowEdge_injective.injOn,
    firstBulkProduct_toList_image P.val augmentedWindowEdge augmentedWindowEdge_injective
      (fun e => pair e.2 e.1) (fun x y => pair_commute _ _ _)]
  rfl

/-- The scalar edge factor of an encoded monomial uses the frozen physical
weight and the original physical source at those exact endpoints. -/
theorem firstBulkGraphPattern_sourceWeight {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (w : LiquidHoneycombWeights) (a : WindowEdge G → ℂ)
    (e : Fin n × Fin n) (he : e ∈ G.edges) :
    completedWindowKernel (physicalWindowKernel w b u) (planeWindowCovariance w b u)
        (augmentedWindowEdge e).1 (augmentedWindowEdge e).2 *
      Complex.exp (augmentedWindowSource G a (augmentedWindowEdge e)) =
    (planeEdgeWeight w (b e.1) (u e.2) : ℂ) *
      Complex.exp (firstBulkGraphSource G b u a (b e.1,u e.2)) := by
  rw [show augmentedWindowSource G a (augmentedWindowEdge e) = a ⟨e,he⟩ from
    firstBulkAugmentedSource_edge G a ⟨e,he⟩]
  rw [show firstBulkGraphSource G b u a (b e.1,u e.2) = a ⟨e,he⟩ from
    firstBulkGraphSource_edge G b u a ⟨e,he⟩]
  simp only [augmentedWindowEdge,completedWindowKernel_physical,physicalWindowKernel]

/-- Every original RG monomial is precisely its encoded physical matching
monomial, including the arbitrary original coefficient and all sources. -/
theorem firstBulkOriginalGraph_monomial {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (P : RGPlanarPattern)
    (hP : FirstBulkGraphContainsPattern G b u P) (w : LiquidHoneycombWeights)
    (a : WindowEdge G → ℂ) (z : ℂ) :
    (rgPlanarPatternSourceMultiplier P (firstBulkGraphSource G b u a ∘ firstNodeOrientEdge) * z *
      ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient w (fun _ => 1) e) •
      ((firstTreePlanarSourceWord P).map
        (fun x => ExteriorAlgebra.ι ℂ (firstBulkGraphField b u x))).prod =
    z • ExteriorAlgebra.map (firstBulkDualGeneratorMap (n+n))
      (bipartitePatternGrassmannMonomial
        (fun e => completedWindowKernel (physicalWindowKernel w b u)
          (planeWindowCovariance w b u) e.1 e.2)
        (augmentedWindowSource G a)
        (firstBulkAugmentPattern G (firstBulkGraphPattern G b u P hP))) := by
  rw [firstBulkGraphPattern_full_monomial G b u P hP w _ z (firstBulkGraphField b u),
    firstBulkAugmentPattern_dual_monomial,smul_smul]
  congr 1
  · congr 1
    apply Finset.prod_congr rfl
    intro e he
    exact (firstBulkGraphPattern_sourceWeight G b u w a e
      ((firstBulkGraphPattern G b u P hP).property.2.1 he)).symm
  · apply congrArg List.prod
    apply List.map_congr_left
    intro e he
    rw [firstBulkGraphField_white,firstBulkGraphField_black]
    rfl

end TiltedIsing.Impl.RG
