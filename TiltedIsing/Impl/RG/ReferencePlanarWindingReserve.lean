-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarHistoryLift
public import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import Mathlib.Tactic

/-! # Paying the residual winding reserve in the shell weight -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The extra exponential of the total line lengths can be put into
the edge weights by increasing their coefficient from `κ` to
`κ + c/2`. This preserves the two-moment factor on every line. -/
theorem referencePlanar_winding_edgeWeight_absorb
    {I : Type*} [Fintype I] (s κ c : ℝ) (hs : 0 ≤ s) (δ : I → ℝ × ℝ) (b : ℝ) :
    Real.exp (c * (b + ∑ i, √(s * ‖δ i‖))) *
        (∏ i, referenceUV_steinerEdgeWeight κ (s • δ i) 0) =
      Real.exp (c*b) * ∏ i, referenceUV_steinerEdgeWeight (κ + c/2) (s • δ i) 0 := by
  rw [mul_add, Real.exp_add, mul_assoc, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply congrArg (Real.exp (c*b) * ·)
  apply Finset.prod_congr rfl
  intro i _
  rw [referenceUV_steinerEdgeWeight, referenceUV_steinerEdgeWeight, dist_zero_right,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  rw [show 2 * (κ + c/2) * √(s * ‖δ i‖) =
    c * √(s * ‖δ i‖) + 2 * κ * √(s * ‖δ i‖) by ring, Real.exp_add]
  ring

/-- In the coherent lift of an actual history the residual winding
reserve charges each incoming block once. The remaining factors are
ordinary quotient line weights at the enlarged exponent. -/
theorem referencePlanar_historyLift_winding_absorb
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r+1)) (u : Fin (q+q+n) → ℝ × ℝ)
    (y : Fin (r+1) → ReferenceUVSquareTorus L) (s κ c : ℝ) (hs : 0 ≤ s) :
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
    let D (x : Fin (q+q+n) → ℝ × ℝ) :=
      ∑ v, √(s * Metric.diam (Set.range (fun j => x ((a.words v).get j))))
    Real.exp (c * (D z + ∑ j : Fin S.toList.length, √(s * dist (z (b j)) (z (w j))))) *
        (∏ i : I, referenceUV_steinerEdgeWeight κ (s • referenceUV_squareCellLift L (δ i)) 0) =
      Real.exp (c * D u) *
        ∏ i : I, referenceUV_steinerEdgeWeight (κ + c/2) (s • referenceUV_squareCellLift L (δ i)) 0 := by
  intro S G hc I p rank k b w fwd d Z z Q δ D
  have he := (referencePlanar_historyLift_windingLength L hL a H root u y s).2
  change D z + (∑ j : Fin S.toList.length, √(s * dist (z (b j)) (z (w j)))) =
    D u + ∑ i : I, √(s * ‖δ i‖) at he
  rw [he]
  have e := referencePlanar_winding_edgeWeight_absorb s κ c hs
    (fun i : I => referenceUV_squareCellLift L (δ i)) (D u)
  simpa only [referenceUV_squareCellLift_norm L hL] using e

end TiltedIsing.Impl.RG
