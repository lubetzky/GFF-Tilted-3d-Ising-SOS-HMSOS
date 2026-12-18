-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationPartitions
public import TiltedIsing.Impl.RG.TruncatedExpectationMarked
import Mathlib.Tactic

/-!
# Connected selection of the polynomial forest expansion

Source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: replica-partition Möbius projection selects connected
forests. This module proves the projection identity for arbitrary moment
polynomials, before the identification with the Gaussian cumulant of even
complete vertices.
-/

public section

open Classical MvPolynomial MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The graph joining precisely distinct vertices in the same partition block. -/
@[expose] def wickPartitionGraph (P : Setoid V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ P i j
  symm := ⟨fun _ _ h => ⟨h.1.symm, P.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem le_wickPartitionGraph_iff (G : SimpleGraph V) (P : Setoid V) :
    G ≤ wickPartitionGraph P ↔ G.reachableSetoid ≤ P := by
  constructor
  · intro h i j hij
    rcases hij with ⟨p⟩
    induction p with
    | nil => exact P.refl _
    | cons h' p ih => exact P.trans (h h').2 ih
  · intro h i j hij
    exact ⟨hij.ne, h hij.reachable⟩

theorem forestHistoryGraph_le_iff (a b : ForestPair V → V)
    (G H : SimpleGraph V) (es : List (ForestPair V)) :
    forestHistoryGraph a b G es ≤ H ↔
      G ≤ H ∧ ∀ e ∈ es, SimpleGraph.edge (a e) (b e) ≤ H := by
  induction es generalizing G with
  | nil => simp [forestHistoryGraph]
  | cons e es ih =>
    simp only [forestHistoryGraph, ih, forestJoinEdge, sup_le_iff,
      List.forall_mem_cons]
    tauto

theorem forestEdgeSetGraph_le_partition_iff (S : Finset (ForestPair V)) (P : Setoid V) :
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).reachableSetoid ≤ P ↔
      ∀ e ∈ S, P e.1.1 e.1.2 := by
  rw [← le_wickPartitionGraph_iff, forestEdgeSetGraph, forestHistoryGraph_le_iff]
  simp only [bot_le, true_and, Finset.mem_toList, SimpleGraph.edge_le_iff,
    wickPartitionGraph]
  apply forall_congr'
  intro e
  have hn := ne_of_lt e.2
  simp [hn]

variable {R : Type*} [CommRing R]

/-- A sequence of pair derivatives of a block-masked moment is zero if any
selected pair crosses blocks, and otherwise is the masked mixed derivative. -/
theorem wickHistoryDerivative_partitionMask (P : Setoid V)
    (es : List (ForestPair V)) (p : MvPolynomial (ForestPair V) R) :
    wickHistoryDerivative es (wickPartitionMask P p) =
      if ∀ e ∈ es, P e.1.1 e.1.2 then
        wickPartitionMask P (wickHistoryDerivative es p) else 0 := by
  induction es generalizing p with
  | nil => simp
  | cons e es ih =>
    simp only [wickHistoryDerivative_cons, pderiv_wickPartitionMask]
    by_cases he : P e.1.1 e.1.2
    · simp only [he, ite_true, ih, List.forall_mem_cons, true_and]
    · simp [he, List.forall_mem_cons]

/-- Masking a polynomial does not change its evaluation at a forest whose
components are contained in partition blocks: all crossing coordinates were
already zero by the minimum-path interpolation. -/
theorem eval_partitionMask_at_forest (P : Setoid V) (G : SimpleGraph V)
    (h : Sym2 V → ℝ) (hGP : G.reachableSetoid ≤ P)
    (p : MvPolynomial (ForestPair V) ℝ) :
    eval (fun e : ForestPair V => forestInterpolation G h e.1.1 e.1.2)
      (wickPartitionMask P p) =
    eval (fun e : ForestPair V => forestInterpolation G h e.1.1 e.1.2) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p e hp =>
    simp only [map_mul, hp, wickPartitionMask_X, eval_X]
    by_cases he : P e.1.1 e.1.2
    · simp [he]
    · have hn : ¬ G.Reachable e.1.1 e.1.2 := fun hr => he (hGP hr)
      simp [he, forestInterpolation_eq_zero_of_not_reachable G h hn]

/-- At a forest interpolation point, a partition keeps precisely the
forests whose connected components it does not separate. -/
theorem eval_forestDerivative_partitionMask (P : Setoid V)
    (S : Finset (ForestPair V)) (h : Sym2 V → ℝ)
    (p : MvPolynomial (ForestPair V) ℝ) :
    eval (fun e : ForestPair V => forestInterpolation
      (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
      h e.1.1 e.1.2) (forestDerivative S (wickPartitionMask P p)) =
    if (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).reachableSetoid ≤ P
    then eval (fun e : ForestPair V => forestInterpolation
      (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
      h e.1.1 e.1.2) (forestDerivative S p) else 0 := by
  change eval _ (wickHistoryDerivative S.toList (wickPartitionMask P p)) = _
  rw [wickHistoryDerivative_partitionMask]
  simp only [Finset.mem_toList]
  simp only [← forestEdgeSetGraph_le_partition_iff]
  split_ifs with hGP
  · exact eval_partitionMask_at_forest P _ h hGP _
  · exact map_zero _

/-- The connected projection keeps a forest derivative exactly when the
forest connects all vertices. No factorization premise is needed for this
polynomial identity. -/
theorem eval_forestDerivative_connectedPolynomial
    (S : Finset (ForestPair V)) (h : Sym2 V → ℝ)
    (p : MvPolynomial (ForestPair V) ℝ) :
    eval (fun e : ForestPair V => forestInterpolation
      (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
      h e.1.1 e.1.2) (forestDerivative S (wickConnectedPolynomial p)) =
    if (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).reachableSetoid = ⊤
    then eval (fun e : ForestPair V => forestInterpolation
      (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
      h e.1.1 e.1.2) (forestDerivative S p) else 0 := by
  let G := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
  let x := fun e : ForestPair V => forestInterpolation G h e.1.1 e.1.2
  change eval x (wickHistoryDerivative S.toList
    (∑ P : Setoid V, C (wickPartitionCoefficient P) * wickPartitionMask P p)) = _
  rw [wickHistoryDerivative_sum]
  simp only [wickHistoryDerivative_C_mul, map_sum, map_mul, eval_C]
  change (∑ P : Setoid V, wickPartitionCoefficient P *
    eval x (forestDerivative S (wickPartitionMask P p))) = _
  dsimp only [x, G]
  simp only [eval_forestDerivative_partitionMask, mul_ite, mul_zero]
  change (∑ P : Setoid V, if G.reachableSetoid ≤ P then
    wickPartitionCoefficient P * eval x (forestDerivative S p) else 0) = _
  calc
    _ = (∑ P : Setoid V, if G.reachableSetoid ≤ P then
        wickPartitionCoefficient P else (0 : ℝ)) * eval x (forestDerivative S p) := by
      rw [Finset.sum_mul]
      simp only [ite_mul, zero_mul]
    _ = _ := by rw [wickPartition_connected_selection]; split_ifs <;> simp [x, G]

/-- The actual finite set of spanning trees, as connected members of the
already constructed forest carrier. -/
@[expose] noncomputable def wickSpanningTrees : Finset (Finset (ForestPair V)) :=
  (forestEdgeSets (fun e : ForestPair V => e.1.1) (fun e => e.1.2)).filter fun S =>
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).reachableSetoid = ⊤

/-- Replica-partition Möbius inversion selects precisely the connected
forests in the proved Brydges–Kennedy polynomial formula. The interpolation
and parameter cube are the original minimum-path interpolation and cube,
not newly postulated tree weights. -/
theorem polynomial_connected_forest_formula
    (p : MvPolynomial (ForestPair V) ℝ) :
    eval (fun _ => (1 : ℝ)) (wickConnectedPolynomial p) =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∫ h in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          eval (fun e : ForestPair V => forestInterpolation
            (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
            (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S h)
            e.1.1 e.1.2) (forestDerivative S p) := by
  rw [polynomial_brydgesKennedy_forest_formula]
  simp only [eval_forestDerivative_connectedPolynomial]
  rw [wickSpanningTrees, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp

/-- Connected forest formula with arbitrary finite vector coefficients.
In particular, complex external coefficients are extracted after the
connected projection, without imposing balance on individual vertices. -/
theorem polynomial_connected_forest_formula_coefficients
    {J B : Type*} [Fintype J] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (p : J → MvPolynomial (ForestPair V) ℝ) (c : J → B) :
    (∑ j, eval (fun _ => (1 : ℝ)) (wickConnectedPolynomial (p j)) • c j) =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∫ h in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          ∑ j, eval (fun e : ForestPair V => forestInterpolation
            (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
            (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S h)
            e.1.1 e.1.2) (forestDerivative S (p j)) • c j := by
  conv_lhs =>
    arg 2
    ext j
    rw [polynomial_connected_forest_formula, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  have hac : (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).IsAcyclic :=
    (mem_forestEdgeSets _ _ S).mp (Finset.mem_filter.mp hS).1
  have hi (j : J) : IntegrableOn (fun h : S → ℝ =>
      eval (fun e : ForestPair V => forestInterpolation
        (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
        (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S h)
        e.1.1 e.1.2) (forestDerivative S (p j)) • c j)
      (Set.Icc (fun _ => 0) (fun _ => 1)) :=
    ((continuous_forestDerivative_interpolation _ _ S hac (p j)).smul
      continuous_const).integrableOn_Icc
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_smul_const]

end TiltedIsing.Impl.RG
