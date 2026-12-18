-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Positivity of forest interpolation

Infrastructure for the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. Thresholding a weighted graph
produces equivalence classes. Their connectivity matrices are positive semidefinite.
Integrating the matrices over thresholds gives the bottleneck interpolation; for a forest
this is exactly the minimum along the unique path.
-/

public section

open scoped BigOperators Matrix
open Classical
open MeasureTheory

namespace TiltedIsing.Impl.RG

variable {V : Type*}

/-- Keep precisely the edges of `G` whose weight is at least the threshold `t`.
Weights are indexed by unordered pairs, as in the forest formula. -/
@[expose] def forestThresholdGraph (G : SimpleGraph V) (h : Sym2 V → ℝ)
    (t : ℝ) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ t ≤ h s(i, j)
  symm := ⟨by intro i j hij; exact ⟨hij.1.symm, by simpa only [Sym2.eq_swap] using hij.2⟩⟩
  loopless := ⟨fun i hi => G.loopless.irrefl i hi.1⟩

/-- The block matrix of connectivity at one threshold. -/
@[expose] noncomputable def forestThresholdMatrix (G : SimpleGraph V)
    (h : Sym2 V → ℝ) (t : ℝ) : Matrix V V ℝ :=
  fun i j => if (forestThresholdGraph G h t).Reachable i j then 1 else 0

/-- The threshold (layer cake) form of forest interpolation, including diagonal entries one.
On forests it equals the minimum-path formula of Theorem 5.10 [`thm:truncated_expectation_bound`]. -/
@[expose] noncomputable def forestInterpolation (G : SimpleGraph V)
    (h : Sym2 V → ℝ) : Matrix V V ℝ :=
  fun i j => ∫ t in (0 : ℝ)..1, forestThresholdMatrix G h t i j

lemma forestThresholdGraph_le (G : SimpleGraph V) (h : Sym2 V → ℝ) (t : ℝ) :
    forestThresholdGraph G h t ≤ G := fun _ _ hij => hij.1

lemma forestThresholdGraph_antitone (G : SimpleGraph V) (h : Sym2 V → ℝ) :
    Antitone (forestThresholdGraph G h) := by
  intro a b hab i j hij
  exact ⟨hij.1, hab.trans hij.2⟩

lemma forestThresholdMatrix_antitone (G : SimpleGraph V) (h : Sym2 V → ℝ)
    (i j : V) : Antitone (fun t => forestThresholdMatrix G h t i j) := by
  classical
  intro a b hab
  have hr : (forestThresholdGraph G h b).Reachable i j →
      (forestThresholdGraph G h a).Reachable i j :=
    SimpleGraph.Reachable.mono (forestThresholdGraph_antitone G h hab)
  simp only [forestThresholdMatrix]
  split_ifs <;> simp_all

lemma forestThresholdMatrix_intervalIntegrable (G : SimpleGraph V) (h : Sym2 V → ℝ)
    (i j : V) : IntervalIntegrable (fun t => forestThresholdMatrix G h t i j) volume 0 1 :=
  (forestThresholdMatrix_antitone G h i j).intervalIntegrable

/-- Connectivity matrices are Gram matrices of the component indicator vectors. -/
theorem connectivityMatrix_posSemidef [Fintype V] (G : SimpleGraph V) :
    (Matrix.of fun i j => if G.Reachable i j then (1 : ℝ) else 0).PosSemidef := by
  classical
  let : Fintype G.ConnectedComponent := Fintype.ofSurjective G.connectedComponentMk
    (fun c => c.exists_rep)
  let B : Matrix G.ConnectedComponent V ℝ :=
    Matrix.of fun c i => if G.connectedComponentMk i = c then 1 else 0
  have hB : B.conjTranspose * B =
      (Matrix.of fun i j => if G.Reachable i j then (1 : ℝ) else 0) := by
    ext i j
    change (∑ c, (if G.connectedComponentMk i = c then (1 : ℝ) else 0) *
      (if G.connectedComponentMk j = c then 1 else 0)) = _
    simp_rw [ite_mul, one_mul, zero_mul]
    simp only [eq_comm (a := G.connectedComponentMk i), Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Matrix.of_apply, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_comm]
  rw [← hB]
  exact Matrix.posSemidef_conjTranspose_mul_self B

/-- Positive semidefiniteness of the threshold matrix. -/
theorem forestThresholdMatrix_posSemidef [Fintype V] (G : SimpleGraph V)
    (h : Sym2 V → ℝ) (t : ℝ) : (forestThresholdMatrix G h t).PosSemidef :=
  connectivityMatrix_posSemidef (forestThresholdGraph G h t)

/-- Positivity of bottleneck interpolation. Acyclicity is only needed for its identification
with the unique-path minimum, not for this positivity statement. -/
theorem forestInterpolation_posSemidef [Fintype V] (G : SimpleGraph V)
    (h : Sym2 V → ℝ) : (forestInterpolation G h).PosSemidef := by
  classical
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, forestInterpolation]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [forestThresholdMatrix]
    rw [SimpleGraph.reachable_comm]
  · intro x
    have hi (i j : V) :=
      ((forestThresholdMatrix_intervalIntegrable G h i j).const_mul (x i)).mul_const (x j)
    have heq : star x ⬝ᵥ (forestInterpolation G h *ᵥ x) =
        ∫ t in (0 : ℝ)..1, star x ⬝ᵥ (forestThresholdMatrix G h t *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
        forestInterpolation]
      have ho (i : V) : IntervalIntegrable
          (fun t => ∑ j, x i * (forestThresholdMatrix G h t i j * x j)) volume 0 1 := by
        convert IntervalIntegrable.sum Finset.univ (fun j _ => hi i j) using 1
        ext t
        simp [mul_assoc]
      rw [intervalIntegral.integral_finsetSum (fun i _ => ho i)]
      apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum (fun j _ => by
        simpa only [mul_assoc] using hi i j)]
      apply Finset.sum_congr rfl
      intro j _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
    rw [heq]
    exact intervalIntegral.integral_nonneg_of_forall (by norm_num) fun t =>
      (forestThresholdMatrix_posSemidef G h t).dotProduct_mulVec_nonneg x

@[simp] theorem forestInterpolation_diag (G : SimpleGraph V) (h : Sym2 V → ℝ) (i : V) :
    forestInterpolation G h i i = 1 := by
  simp [forestInterpolation, forestThresholdMatrix, SimpleGraph.Reachable.rfl]

/-- Disconnected vertices have interpolation value zero. -/
theorem forestInterpolation_eq_zero_of_not_reachable (G : SimpleGraph V)
    (h : Sym2 V → ℝ) {i j : V} (hij : ¬ G.Reachable i j) :
    forestInterpolation G h i j = 0 := by
  have hn t : ¬ (forestThresholdGraph G h t).Reachable i j :=
    fun hr => hij (hr.mono (forestThresholdGraph_le G h t))
  simp [forestInterpolation, forestThresholdMatrix, hn]

end TiltedIsing.Impl.RG
