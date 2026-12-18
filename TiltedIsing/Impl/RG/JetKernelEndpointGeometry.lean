-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelInitialMomentNorm
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesCarriers
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-!
# Diameter weights under the source minimum-tree weight

A simple path pays its distance through the finite
sum of graph rows. Summing both orientations costs two, exactly the
reserve in the source exponential `exp(2 κ ell)`.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A finite connected graph pays a pseudometric distance through
its directed edge sum. No degree-dependent constant is introduced. -/
theorem jetFiniteGraph_distance_le_sum {n : ℕ} (G : SimpleGraph (Fin n))
    (hc : G.Connected) (d : Fin n → Fin n → ℝ)
    (hd : ∀ i j, 0 ≤ d i j) (hzero : ∀ i, d i i = 0)
    (htri : ∀ i j k, d i k ≤ d i j + d j k) (i j : Fin n) :
    d i j ≤ ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then d u v else 0 := by
  let row := fun u => ∑ v : Fin n, if G.Adj u v then d u v else 0
  have hr (u : Fin n) : 0 ≤ row u := by
    apply Finset.sum_nonneg
    intro v _
    split_ifs <;> simp [hd]
  have hw {u v : Fin n} (p : G.Walk u v) (hp : p.IsPath) :
      d u v ≤ ∑ z ∈ p.support.toFinset, row z := by
    induction p with
    | @nil u => simpa [hzero] using hr u
    | @cons u v w huv p ih =>
      obtain ⟨ht, hu⟩ := (SimpleGraph.Walk.cons_isPath_iff huv p).mp hp
      have he : d u v ≤ row u := by
        calc
          _ = (if G.Adj u v then d u v else 0) := by simp [huv]
          _ ≤ row u := Finset.single_le_sum
            (f := fun z => if G.Adj u z then d u z else 0)
            (fun z _ => by split_ifs; exact hd _ _; exact le_rfl) (Finset.mem_univ v)
      have hh := htri u v w
      have hh' := ih ht
      rw [SimpleGraph.Walk.support_cons, List.toFinset_cons, Finset.sum_insert (by simpa only [List.mem_toFinset] using hu)]
      exact hh.trans (add_le_add he hh')
  obtain ⟨p, hp⟩ := hc.exists_isPath i j
  exact (hw p hp).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun z _ _ => hr z))

/-- The source stretched edge length is symmetric. -/
theorem jetSourceEdgeLength_symm {n : ℕ} (s : ℝ) (x : Fin n → ℤ × ℤ) (i j : Fin n) :
    conditionalRGScaledEdgeLength s (x i) (x j) =
      conditionalRGScaledEdgeLength s (x j) (x i) := by
  unfold conditionalRGScaledEdgeLength momentumNorm
  congr 2
  ring

/-- The directed edge sum is twice the source's unoriented cost. -/
theorem jetSourceTree_directed_cost {n : ℕ} (s : ℝ) (x : Fin n → ℤ × ℤ)
    (G : SimpleGraph (Fin n)) :
    (∑ i : Fin n, ∑ j : Fin n,
      if G.Adj i j then conditionalRGScaledEdgeLength s (x i) (x j) else 0) =
        2 * conditionalRGPositionTreeCost s x G := by
  have hp (i j : Fin n) :
      (if G.Adj i j then conditionalRGScaledEdgeLength s (x i) (x j) else 0) =
      (if i < j ∧ G.Adj i j then conditionalRGScaledEdgeLength s (x i) (x j) else 0) +
      (if j < i ∧ G.Adj j i then conditionalRGScaledEdgeLength s (x j) (x i) else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, not_lt.mpr hij.le]
    · subst j; simp
    · simp [hij, not_lt.mpr hij.le, G.adj_comm, jetSourceEdgeLength_symm]
  simp_rw [hp, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j =>
    if j < i ∧ G.Adj j i then conditionalRGScaledEdgeLength s (x j) (x i) else 0)]
  unfold conditionalRGPositionTreeCost
  ring

end TiltedIsing.Impl.RG
