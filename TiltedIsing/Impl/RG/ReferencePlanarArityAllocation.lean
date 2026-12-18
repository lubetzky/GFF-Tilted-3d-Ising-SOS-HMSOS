-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarActualWeightedBlock
public import TiltedIsing.Impl.RG.ReferenceUVTorusBlockAllocation
import Mathlib.Tactic

/-! # Passing from the weighted block bound to incoming order allocations -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The nonlinear arity factorial is paid once for both the marked
defect and the finite-size forcing. This uses the same allocation
equivalences and the same bare factorials for the two terms. -/
theorem referencePlanar_p115_arityBudget_le_of_blockBounds
    {r q k : ℕ} (b : ℕ) (C E : ℝ≥0∞)
    (M D P : ℕ → ℕ → Fin (2*k+1) → ℝ≥0∞)
    (Z : ∀ S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) k),
      referenceUV_fullIncomingFamily S → ℝ≥0∞) :
    letI : DecidablePred (fun S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) k) =>
      referenceUV_fullIncomingFamily S) := Classical.decPred _
    let V := {S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) k) // referenceUV_fullIncomingFamily S}
    let pol (S : V) :=
      let l := referenceUV_incomingBlockEnumeration S.val S.property
      ENNReal.ofReal ((∏ i : S.val, ((l.couplingOrder i).factorial : ℝ)*((l.sourceOrder i).factorial : ℝ)) /
        ((r.factorial : ℝ)*(q.factorial : ℝ)))
    let marked (S : V) :=
      let l := referenceUV_incomingBlockEnumeration S.val S.property
      referenceUV_markedAllocationProduct
        (fun i : S.val => M (l.couplingOrder i) (l.sourceOrder i) i.val.2)
        (fun i : S.val => D (l.couplingOrder i) (l.sourceOrder i) i.val.2)
    let planar (S : V) :=
      let l := referenceUV_incomingBlockEnumeration S.val S.property
      ∏ i : S.val, P (l.couplingOrder i) (l.sourceOrder i) i.val.2
    let R := (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
    let Q := (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
    (∀ S : V, S.val.card = b → Z S.val S.property ≤ C * (pol S * (marked S + E * planar S))) →
    (b.factorial : ℝ≥0∞) * (∑ S : V, if S.val.card = b then Z S.val S.property else 0) ≤
      C * (∑ e ∈ R, ∑ s ∈ Q, ∑ f : Fin b → Fin (2*k+1),
        (referenceUV_markedAllocationProduct (fun i => M (e i) (s i) (f i))
          (fun i => D (e i) (s i) (f i)) + E * (∏ i, P (e i) (s i) (f i)))) := by
  classical
  intro V pol marked planar R Q hZ
  let H (S : V) := if S.val.card = b then pol S * marked S else 0
  let K (S : V) := if S.val.card = b then pol S * planar S else 0
  let A (e s : Fin b → ℕ) (f : Fin b → Fin (2*k+1)) :=
    referenceUV_markedAllocationProduct (fun i => M (e i) (s i) (f i))
      (fun i => D (e i) (s i) (f i))
  let B (e s : Fin b → ℕ) (f : Fin b → Fin (2*k+1)) := ∏ i, P (e i) (s i) (f i)
  have hH : (b.factorial : ℝ≥0∞) * (∑ S : V, H S) ≤ ∑ e ∈ R, ∑ s ∈ Q, ∑ f, A e s f :=
    referenceUV_torusMarkedBlockAllocations_le (r := r) (q := q) b M D
  have hK : (b.factorial : ℝ≥0∞) * (∑ S : V, K S) ≤ ∑ e ∈ R, ∑ s ∈ Q, ∑ f, B e s f :=
    referenceUV_torusBlockAllocations_le (r := r) (q := q) b P
  have hterm (S : V) : (if S.val.card = b then Z S.val S.property else 0) ≤ C * (H S + E * K S) := by
    by_cases hS : S.val.card = b
    · simpa only [H, K, ite_eq_left hS, mul_add, mul_left_comm (pol S)] using hZ S hS
    · simp [H, K, hS]
  have hs : (∑ S : V, C * (H S + E * K S)) =
      C * ((∑ S : V, H S) + E * ∑ S : V, K S) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    _ ≤ (b.factorial : ℝ≥0∞) * ∑ S : V, C * (H S + E * K S) :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun S _ => hterm S)
    _ = C * ((b.factorial : ℝ≥0∞) * (∑ S : V, H S) +
        E * ((b.factorial : ℝ≥0∞) * (∑ S : V, K S))) := by
      rw [hs]
      simp only [mul_add]
      ac_rfl
    _ ≤ C * ((∑ e ∈ R, ∑ s ∈ Q, ∑ f, A e s f) + E * (∑ e ∈ R, ∑ s ∈ Q, ∑ f, B e s f)) :=
      mul_le_mul' le_rfl (add_le_add hH (mul_le_mul' le_rfl hK))
    _ = _ := by simp only [Finset.mul_sum, Finset.sum_add_distrib, A, B]

end TiltedIsing.Impl.RG
