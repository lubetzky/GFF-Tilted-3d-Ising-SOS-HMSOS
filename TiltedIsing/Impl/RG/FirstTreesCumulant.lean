-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesGram
public import TiltedIsing.Impl.RG.FirstNodeEnvelope
import Mathlib.Tactic

/-! # The finite cumulant-to-marked-tree estimate

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The cumulant on the left is the actual Gaussian
Berezin cumulant; the positive sum on the right retains every eligible
marking, with the remaining determinant estimated internally by Gram–Hadamard.
This is the finite comparison, before summing the input supports and
converting labelled trees with their factorials into the rooted recursion.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG
open Grassmann
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The positive marked-tree majorant for a fixed family of integrated
occurrences. It contains actual propagator norms and only the Gram
norms of the uncontracted occurrences. -/
@[expose] noncomputable def firstTreeMarkedMajorant {q : ℕ}
    (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) (u v : Fin q → E) : ℝ :=
  ∑ S ∈ wickSpanningTrees (V := V),
    ∑ h ∈ compatibleContractionHistories S.toList b w,
      ‖contractionCovarianceProduct C h‖ * firstTreeResidualGramWeight u v h

/-- Every fermionic history sign has complex norm one. -/
theorem firstTree_unitSign_norm (ε : ℤˣ) : ‖(ε : ℂ)‖ = 1 := by
  rcases Int.isUnit_iff.mp ε.isUnit with h | h <;> simp [h]

/-- Absolute-value comparison for the connected determinant projection.
In particular, interpolation integration has no hidden volume cost. -/
theorem firstTreeReplica_norm_le {q : ℕ}
    (b w : Fin q → V) (u v : Fin q → E) :
    ‖gaussianReplicaConnectedMoment b w (fun i j => ⟪u i, v j⟫_ℂ)‖ ≤
      firstTreeMarkedMajorant b w (fun i j => ⟪u i, v j⟫_ℂ) u v := by
  erw [gaussianReplicaConnectedMoment_signed_tree_expansion b w
    (Matrix.of fun i j => ⟪u i, v j⟫_ℂ)]
  unfold firstTreeMarkedMajorant
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro S hS
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro h hh
  simp only [norm_mul, firstTree_unitSign_norm, one_mul]
  exact mul_le_mul_of_nonneg_left (firstTreeResidualIntegral_le S b w u v h)
    (norm_nonneg _)

/-- Actual external-Grassmann coefficient comparison. Complete vertices
are even, while integrated subwords may be odd or unbalanced. Repeated
physical labels are allowed. The prescribed external coefficient is
extracted after the connected operation, exactly as in Theorem 5.10 [`thm:truncated_expectation_bound`]. -/
theorem firstTreeExternalCoefficient_norm_le [Nonempty V] {m q d t : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (heven : ∀ i, Even (a.words i).length)
    (u v : Fin q → E) (hC : ∀ i j, C (b i) (w j) = ⟪u i, v j⟫_ℂ)
    (externalMonomial : Finset (Fin (2*d))) :
    ‖(monomialBasis d).coord externalMonomial
      (gaussianCovarianceJointCumulant C
        (a.insertion (gaussianPhysicalSourceVectors b w e)))‖ ≤
      firstTreeMarkedMajorant a.blackVertex a.whiteVertex (C.submatrix b w) u v *
        ‖(monomialBasis d).coord externalMonomial (ExteriorAlgebra.ιMulti ℂ t e)‖ := by
  have hm : C.submatrix b w = (fun i j => ⟪u i, v j⟫_ℂ) := by
    ext i j
    exact hC i j
  rw [a.physical_cumulant b w e C heven]
  simp only [map_smul, smul_eq_mul, norm_mul]
  obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
  rw [hε, firstTree_unitSign_norm, one_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change ‖gaussianReplicaConnectedMoment a.blackVertex a.whiteVertex _‖ ≤ _
  rw [hm]
  exact firstTreeReplica_norm_le a.blackVertex a.whiteVertex u v

/-- Restoring deleted endpoints in the residual Gram product is a genuine
upper bound after padding every occurrence cost by one. This step is
uniform in the number of tree contractions, including an empty remainder. -/
theorem firstTreeResidualGramWeight_le_completed {q r : ℕ}
    (u v : Fin q → E) (h : ContractionHistory q r) :
    firstTreeResidualGramWeight u v h ≤
      (∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖) := by
  exact mul_le_mul
    (firstNode_selected_product_le (contractionResidualBlack h) (fun i => ‖u i‖)
      (fun i => norm_nonneg _))
    (firstNode_selected_product_le (contractionResidualWhite h) (fun i => ‖v i‖)
      (fun i => norm_nonneg _))
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => by positivity)

end TiltedIsing.Impl.RG
