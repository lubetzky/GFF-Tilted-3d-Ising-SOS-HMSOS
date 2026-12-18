-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepGraphFreeSource
import Mathlib.Tactic

/-! # The canonical pure-source carrier in finite physical coordinates

Remark 4.5 [`rem:rg-sources`]; Theorem 5.13 [`thm:bulk-first-step`] and the proof of Theorem 5.13 [`thm:bulk-first-step`]. This is a finite
representation of the independent source set; it imposes no inclusion in Ω.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- The original black-vertex/orientation label of a physical graph edge. -/
def firstBulkGraphSourceEdge {n : ℕ} (b u : Fin n ↪ HexCoord)
    (e : Fin n × Fin n) : FirstSourceEdge :=
  (b e.1,edgeOrientation (blackVertex (b e.1)) (whiteVertex (u e.2)))

/-- The encoded source has the original physical white endpoint. -/
theorem firstBulkGraphSourceEdge_neighbor {n : ℕ} (b u : Fin n ↪ HexCoord)
    (e : Fin n × Fin n)
    (he : honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2))) :
    honeycombNeighborCoord (firstBulkGraphSourceEdge b u e).1
      (firstBulkGraphSourceEdge b u e).2 = u e.2 := by
  obtain ⟨r,hr⟩ := (honeycomb_adj_black_iff _ _).mp he
  change honeycombNeighborCoord (b e.1)
    (edgeOrientation (blackVertex (b e.1)) (whiteVertex (u e.2))) = u e.2
  rw [hr,edgeOrientation_blackNeighbor]
  exact (congrArg Prod.fst hr).symm

/-- Different represented physical edges have different canonical source labels. -/
theorem firstBulkGraphSourceEdge_injective {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2))) :
    Function.Injective (fun d : WindowEdge G => firstBulkGraphSourceEdge b u d.val) := by
  intro d e h
  change firstBulkGraphSourceEdge b u d.val = firstBulkGraphSourceEdge b u e.val at h
  apply Subtype.ext
  apply Prod.ext
  · exact b.injective (congrArg Prod.fst h)
  · apply u.injective
    rw [← firstBulkGraphSourceEdge_neighbor b u d.val (hadj _ d.property),
      ← firstBulkGraphSourceEdge_neighbor b u e.val (hadj _ e.property),h]

/-- The finite original source set represented by a physical graph. -/
noncomputable def firstBulkGraphSourceSet {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) : Finset FirstSourceEdge :=
  Finset.univ.image (fun d : WindowEdge G => firstBulkGraphSourceEdge b u d.val)

/-- Source values on the original black-vertex/orientation carrier. -/
noncomputable def firstBulkGraphFreeSourceValues {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord) (a : WindowEdge G → ℂ) (e : FirstSourceEdge) : ℂ :=
  firstBulkGraphSource G b u a (e.1,honeycombNeighborCoord e.1 e.2)

set_option backward.isDefEq.respectTransparency false in
/-- The original canonical pure-source sum equals the exact matching
adapter's free source, with all physical edge factors and signs retained. -/
theorem firstBulkGraphFreeSource_original {n : ℕ} (G : FiniteBipartiteGraph n)
    (b u : Fin n ↪ HexCoord)
    (hadj : ∀ e ∈ G.edges, honeycomb.Adj (blackVertex (b e.1)) (whiteVertex (u e.2)))
    (w : LiquidHoneycombWeights) (a : WindowEdge G → ℂ) :
    (∑ e ∈ firstBulkGraphSourceSet G b u,
      firstSourceFreeCoefficient w (fun _ => 1) (firstBulkGraphFreeSourceValues G b u a) e •
        (ExteriorAlgebra.ι ℂ (firstBulkGraphField b u
          (whiteVertex (honeycombNeighborCoord e.1 e.2))) *
          ExteriorAlgebra.ι ℂ (firstBulkGraphField b u (blackVertex e.1)))) =
    ExteriorAlgebra.map (firstBulkDualGeneratorMap (n+n))
      (bipartiteFreeSource (completeWindowGraph (n+n))
        (fun e => completedWindowKernel (physicalWindowKernel w b u)
          (planeWindowCovariance w b u) e.1 e.2) (augmentedWindowSource G a)) := by
  rw [firstBulkAugmented_dual_freeSource,firstBulkGraphSourceSet,
    Finset.sum_image (firstBulkGraphSourceEdge_injective G b u hadj).injOn]
  apply Finset.sum_congr rfl
  intro d hd
  have hn := firstBulkGraphSourceEdge_neighbor b u d.val (hadj _ d.property)
  rw [firstSourceFreeCoefficient,rgPlanarBerezinEdgeCoefficient_blackNeighbor]
  simp only [firstBulkGraphFreeSourceValues]
  rw [hn]
  change ((planeEdgeWeight w (b d.val.1) (u d.val.2) : ℂ) *
      (Complex.exp (firstBulkGraphSource G b u a (b d.val.1,u d.val.2))-1)) •
      (ExteriorAlgebra.ι ℂ (firstBulkGraphField b u (whiteVertex (u d.val.2))) *
        ExteriorAlgebra.ι ℂ (firstBulkGraphField b u (blackVertex (b d.val.1)))) = _
  have hs : firstBulkGraphSource G b u a (b d.val.1,u d.val.2) = a d :=
    firstBulkGraphSource_edge G b u a d
  rw [hs,firstBulkGraphField_white,firstBulkGraphField_black]
  simp only [augmentedWindowEdge,completedWindowKernel_physical,physicalWindowKernel]
  rfl

end TiltedIsing.Impl.RG
