-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationReplica
public import TiltedIsing.Impl.RG.TruncatedExpectationTrees
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic

/-!
# Interpolation integral and residual covariance of a marked tree

Source Theorem 5.10 [`thm:truncated_expectation_bound`]; the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]: signed contracted covariances are outside
the parameter integral, and the remaining determinant is the original
covariance restricted to unused occurrences and multiplied by the
minimum-path interpolation matrix.
-/

public section

open Classical MvPolynomial MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The original forest interpolation, sampled at the canonical pair
variables. It is minimum along the unique forest path, zero between
components, and one on the diagonal, by the forest API. -/
@[expose] noncomputable def wickForestPoint (S : Finset (ForestPair V))
    (s : S → ℝ) (e : ForestPair V) : ℝ :=
  forestInterpolation
    (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
    (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S s)
    e.1.1 e.1.2

theorem continuous_wickForestPoint {S : Finset (ForestPair V)}
    (hac : (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).IsAcyclic) :
    Continuous (wickForestPoint S) := by
  apply continuous_pi
  intro e
  exact (continuous_forestInterpolation hac e.1.1 e.1.2).comp
    (continuous_forestEdgeParameters _ _ S)

/-- The actual residual covariance, with original occurrence labels and
minimum-path factors. The matrix has `q - S.card` rows and columns, since
`S.toList.length = S.card`. -/
@[expose] noncomputable def wickResidualMatrix {q : ℕ} (S : Finset (ForestPair V))
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) ℂ) (s : S → ℝ)
    (h : ContractionHistory q S.toList.length) :
    Matrix (Fin (q - S.toList.length)) (Fin (q - S.toList.length)) ℂ :=
  fun i j =>
    (forestInterpolation
      (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S)
      (forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S s)
      (b (contractionResidualBlack h i)) (w (contractionResidualWhite h j)) : ℂ) *
        C₀ (contractionResidualBlack h i) (contractionResidualWhite h j)

theorem eval_wickMatrixPolynomial_interpolation {q : ℕ}
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) ℂ)
    (G : SimpleGraph V) (s : Sym2 V → ℝ) (i j : Fin q) :
    eval (fun e : ForestPair V => (forestInterpolation G s e.1.1 e.1.2 : ℂ))
      (wickMatrixPolynomial b w C₀ i j) =
        (forestInterpolation G s (b i) (w j) : ℂ) * C₀ i j := by
  rw [wickMatrixPolynomial_eq_map, map_mul, eval_complex_map_real,
    eval_forestPairPolynomial_interpolation, eval_C]

/-- The complementary polynomial minor evaluates to exactly the remaining
interpolated covariance determinant in the source. -/
theorem eval_contractionHistoryMinor {q : ℕ} (S : Finset (ForestPair V))
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) ℂ) (s : S → ℝ)
    (h : ContractionHistory q S.toList.length) :
    eval (fun e => (wickForestPoint S s e : ℂ)) (contractionHistoryMinor S.toList b w C₀ h) =
      (wickResidualMatrix S b w C₀ s h).det := by
  unfold contractionHistoryMinor
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact eval_wickMatrixPolynomial_interpolation b w C₀ _ _ _ _

theorem integrableOn_contractionHistoryMinor {q : ℕ} {S : Finset (ForestPair V)}
    (hS : S ∈ wickSpanningTrees (V := V))
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) ℂ)
    (h : ContractionHistory q S.toList.length) :
    IntegrableOn (fun s : S → ℝ =>
      eval (fun e => (wickForestPoint S s e : ℂ)) (contractionHistoryMinor S.toList b w C₀ h))
      (Set.Icc (fun _ => 0) (fun _ => 1)) := by
  have hac := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp hS).1
  apply Continuous.integrableOn_Icc
  apply (MvPolynomial.continuous_eval (contractionHistoryMinor S.toList b w C₀ h)).comp
  apply continuous_pi
  intro e
  exact Complex.continuous_ofReal.comp ((continuous_apply e).comp (continuous_wickForestPoint hac))

/-- Number of contractions cannot exceed the available occurrence count:
the history has that many distinct original black labels. -/
theorem contractionHistory_le {q r : ℕ} (h : ContractionHistory q r) : r ≤ q := by
  have hl := (contractionHistoryBlack_nodup h).length_le_card
  simpa only [contractionHistoryBlack_length, Fintype.card_fin] using hl

/-- For each actual marking of a spanning tree, the residual matrix has
exactly the source dimension `q - n + 1`. -/
theorem wickResidualMatrix_dimension [Nonempty V] {q : ℕ} {S : Finset (ForestPair V)}
    (hS : S ∈ wickSpanningTrees (V := V)) (h : ContractionHistory q S.toList.length) :
    q - S.toList.length = q + 1 - Fintype.card V := by
  have hc := wickSpanningTrees_card hS
  have hl := contractionHistory_le h
  simp only [Finset.length_toList] at hl ⊢
  omega

/-- The marked-tree expansion with contracted covariances outside the
integral and the actual residual interpolated determinant inside. This is
the Gaussian replica-projection identity, which by itself does not identify the expansion with the
source's external-Grassmann cumulant. -/
theorem gaussianReplicaConnectedMoment_tree_expansion {q : ℕ}
    (b w : Fin q → V) (C₀ : Matrix (Fin q) (Fin q) ℂ) :
    gaussianReplicaConnectedMoment b w C₀ =
      ∑ S ∈ wickSpanningTrees (V := V),
        ∑ h : ContractionHistory q S.toList.length,
          contractionHistoryWeight S.toList b w C₀ h *
            ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix S b w C₀ s h).det := by
  rw [gaussianReplicaConnectedMoment_marked_tree_expansion]
  apply Finset.sum_congr rfl
  intro S hS
  change (∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    ∑ h : ContractionHistory q S.toList.length,
      contractionHistoryWeight S.toList b w C₀ h *
        eval (fun e => (wickForestPoint S s e : ℂ)) (contractionHistoryMinor S.toList b w C₀ h)) = _
  rw [integral_finsetSum Finset.univ (fun h _ =>
    (integrableOn_contractionHistoryMinor hS b w C₀ h).const_mul _)]
  apply Finset.sum_congr rfl
  intro h _
  rw [integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun s => eval_contractionHistoryMinor S b w C₀ s h

end TiltedIsing.Impl.RG
