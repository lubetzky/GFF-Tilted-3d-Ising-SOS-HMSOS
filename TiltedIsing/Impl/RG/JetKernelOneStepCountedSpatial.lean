-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import Mathlib.Tactic

/-!
# Complete positive spatial summation on the actual history carrier

 The inputs of the theorem below are primitive
child masses, individual covariance row bounds and a pointwise weight-gluing
bound. Convergence and the integrated history estimate are conclusions.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

noncomputable section ClassicalFiniteEquality

@[expose] local instance classicalFinDecidableEq (s : ℕ) : DecidableEq (Fin s) := Classical.decEq _

/-- `b,w` are the contracted occurrence owners and
`root` is the vertex containing the pinned external occurrence. `A i`
is the weighted absolute child kernel in label/relative-position
coordinates; `N i` bounds its sum. Every `row h y i` is an individual
weighted tree line, uniformly summable with bound `B`. The graph and
its parent edges are extracted from the actual Wick tree of `h`.
`hF` is the pointwise consequence of weight gluing and Gram--Hadamard,
with residual determinant cost `D`. The conclusion proves absolute
convergence and bounds the complete positive spatial BBF sum by the
ACTUAL counted tree/assignment majorant. No integrated output estimate
or convergence of a contracted kernel is a premise. -/
theorem jetKernelOneStep_counted_spatial_sum
    {X : Type*} [AddCommGroup X] {s q : ℕ} [Nonempty (Fin s)]
    {Y : Fin s → Type*} (b w : Fin q → Fin s) (root : Fin s)
    (A : (i : Fin s) → Y i → ℝ) (N : Fin s → ℝ)
    (hA : ∀ i y, 0 ≤ A i y) (hAs : ∀ i, Summable (A i))
    (hN : ∀ i, ∑' y, A i y ≤ N i)
    (row : JetKernelOneStepWickHistories b w → ((i : Fin s) → Y i) →
      {i : Fin s // i ≠ root} → X → ℝ)
    (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hrow : ∀ h y i x, 0 ≤ row h y i x)
    (hrs : ∀ h y i, Summable (row h y i))
    (hrB : ∀ h y i, ∑' x, row h y i x ≤ B)
    (F : JetKernelOneStepWickHistories b w →
      (((i : Fin s) → Y i) × {x : Fin s → X // x root = 0}) → ℝ)
    (hn : ∀ h z, 0 ≤ F h z)
    (hF : ∀ h y x,
      let G := forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1)
        (fun e => e.val.2) h.1.val
      F h (y, x) ≤ D * (∏ i, A i (y i)) *
        ∏ i, row h y i
          (x.val i.val - x.val (renormalizedAnchorParent G
            (wickSpanningTrees_isTree h.1.property).connected root i))) :
    Summable (fun z => ∑ h, F h z) ∧
      (∑' z, ∑ h, F h z) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q // Sum.elim b w j = v})) : ℝ) *
          (D * (∏ i, N i) * B ^ (s - 1)) := by
  have hNN (i : Fin s) : 0 ≤ N i := (tsum_nonneg (hA i)).trans (hN i)
  have hsp (h : JetKernelOneStepWickHistories b w) :
      Summable (F h) ∧ (∑' z, F h z) ≤ D * (∏ i, N i) * B ^ (s - 1) := by
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1)
      (fun e => e.val.2) h.1.val
    have hh := jetKernelOneStep_graph_spatial_sum G
      (wickSpanningTrees_isTree h.1.property).connected root A N hA hAs hN
      (row h) (fun _ => B) (fun _ => hB) (hrow h) (hrs h) (hrB h)
      D hD (F h) (hn h) (hF h)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin] using hh
  exact jetKernelOneStep_history_spatial_sum_le_count b w F _ (mul_nonneg (mul_nonneg hD (Finset.prod_nonneg (fun i _ => hNN i))) (pow_nonneg hB _))
    (fun h => (hsp h).1) (fun h => (hsp h).2)

end ClassicalFiniteEquality

end TiltedIsing.Impl.RG
