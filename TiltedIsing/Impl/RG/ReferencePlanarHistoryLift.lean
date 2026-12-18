-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCoherentTreeLift
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
public import TiltedIsing.Impl.RG.TruncatedExpectationNode
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic

/-! # The common lift for an actual BBF history -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The residual length reserve is the sum of the original incoming
diameters and the quotient lengths of the actual selected tree lines.
The coherent vertex translations leave each block's internal geometry
unchanged. Both line orientations use the original black–white order. -/
theorem referencePlanar_historyLift_windingLength
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r+1)) (u : Fin (q+q+n) → ℝ × ℝ)
    (y : Fin (r+1) → ReferenceUVSquareTorus L) (s : ℝ) :
    let S := H.1.val
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hc := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent G hc root
    let rank := fun i => G.dist i root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (j : Fin S.toList.length) :=
      Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding H.2.val j))
    let w (j : Fin S.toList.length) :=
      Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding H.2.val j))
    let fwd (i : I) : Bool := decide (a.owner (b (k i)) = i.val)
    let d (i : I) := u (b (k i)) - u (w (k i))
    let Z := referencePlanar_coherentTreeLift L root rank p
      (renormalizedAnchorParent_decreases G hc root) fwd y d
    let z (j : Fin (q+q+n)) := Z (a.owner j) + u j
    let Q (i : I) := referenceUV_toSquareTorus L (d i)
    let δ (i : I) := if fwd i then y i.val + (Q i - y (p i)) else y (p i) + (Q i - y i.val)
    (∀ i, z (b (k i)) - z (w (k i)) = referenceUV_squareCellLift L (δ i)) ∧
    ((∑ v, √(s * Metric.diam (Set.range (fun j => z ((a.words v).get j))))) +
        ∑ j : Fin S.toList.length, √(s * dist (z (b j)) (z (w j))) =
      (∑ v, √(s * Metric.diam (Set.range (fun j => u ((a.words v).get j))))) +
        ∑ i : I, √(s * ‖δ i‖)) := by
  intro S G hc I p rank k b w fwd d Z z Q δ
  have hline (i : I) : z (b (k i)) - z (w (k i)) = referenceUV_squareCellLift L (δ i) := by
    have h := referencePlanar_coherentTreeLift_line L root rank p
      (renormalizedAnchorParent_decreases G hc root) fwd y d i
    change (if fwd i then Z i.val + (d i - Z (p i)) else Z (p i) + (d i - Z i.val)) =
      referenceUV_squareCellLift L (δ i) at h
    have he : (a.owner (b (k i)) = i.val ∧ a.owner (w (k i)) = p i) ∨
        (a.owner (b (k i)) = p i ∧ a.owner (w (k i)) = i.val) :=
      Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints S H.1.property root
        a.blackVertex a.whiteVertex H.2 i)
    rcases he with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · have hf : fwd i = true := by simp [fwd, hb]
      rw [ite_eq_left hf] at h
      rw [← h]
      dsimp only [z, d]
      rw [hb, hw]
      abel
    · have hne : a.owner (b (k i)) ≠ i.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root i).ne.symm
      have hf : fwd i = false := by simp [fwd, hne]
      simp only [hf, Bool.false_eq_true, ite_false] at h
      rw [← h]
      dsimp only [z, d]
      rw [hb, hw]
      abel
  refine ⟨hline, ?_⟩
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro v _
    let Y := Set.range (fun j : Fin (a.words v).length => u ((a.words v).get j))
    have hy : Set.range (fun j : Fin (a.words v).length => z ((a.words v).get j)) =
        (fun x : ℝ × ℝ => Z v + x) '' Y := by
      rw [← Set.range_comp]
      congr 1
      funext j
      change Z (a.owner ((a.words v).get j)) + u ((a.words v).get j) =
        Z v + u ((a.words v).get j)
      rw [a.support v _ (List.get_mem _ _)]
    have hi : Isometry (fun x : ℝ × ℝ => Z v + x) := by
      apply Isometry.of_dist_eq
      intro x y
      simp only [dist_eq_norm]
      congr 1
      abel
    rw [hy, hi.diam_image]
  · symm
    apply Fintype.sum_equiv k
    intro i
    rw [dist_eq_norm, hline, referenceUV_squareCellLift_norm L hL]

end TiltedIsing.Impl.RG
