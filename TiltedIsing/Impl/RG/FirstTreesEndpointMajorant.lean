-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesMarkings
import Mathlib.Tactic

/-! # Actual cumulants bounded by independent marked tree endpoints

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The finite estimate here removes signs, interpolation
integrals and distinctness constraints by proved inequalities. Its right
side is the ordinary edge-product sum over trees, with a completed node
factor. The subsequent labelled-tree factorial comparison is separate.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG
open Grassmann
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The full endpoint-relaxed tree sum for a fixed occurrence family.
Each undirected edge includes both possible contraction orientations. -/
@[expose] noncomputable def firstTreeEndpointSum {q : ℕ}
    (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) : ℝ :=
  ∑ S ∈ wickSpanningTrees (V := V),
    (S.toList.map fun e => firstTreeEdgeWeight e b w C).prod

/-- All residual determinant costs can be restored to the full padded
node product, and all distinct markings relaxed to independent endpoints. -/
theorem firstTreeMarkedMajorant_le_endpoints {q : ℕ}
    (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) (u v : Fin q → E) :
    firstTreeMarkedMajorant b w C u v ≤
      firstTreeEndpointSum b w C * ((∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖)) := by
  unfold firstTreeMarkedMajorant firstTreeEndpointSum
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro S hS
  let B := (∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  calc
    _ ≤ ∑ h ∈ compatibleContractionHistories S.toList b w,
        ‖contractionCovarianceProduct C h‖ * B := by
      apply Finset.sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_left
        (firstTreeResidualGramWeight_le_completed u v h) (norm_nonneg _)
    _ = firstTreeHistoryNormSum S.toList b w C * B := by
      rw [firstTreeHistoryNormSum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (firstTreeHistoryNormSum_le S.toList b w C) hB

/-- The actual connected Gaussian determinant projection is bounded by
an endpoint-marked tree sum with no remaining determinant, sign, or
interpolation integral. The cost of restoring tree endpoints is explicit. -/
theorem firstTreeReplica_norm_le_endpoints {q : ℕ}
    (b w : Fin q → V) (u v : Fin q → E) :
    ‖gaussianReplicaConnectedMoment b w (Matrix.of fun i j => ⟪u i,v j⟫_ℂ)‖ ≤
      firstTreeEndpointSum b w (Matrix.of fun i j => ⟪u i,v j⟫_ℂ) *
        ((∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖)) :=
  (firstTreeReplica_norm_le b w u v).trans
    (firstTreeMarkedMajorant_le_endpoints b w _ u v)

/-- External coefficient form of the finite cumulant comparison, retaining
the actual Berezin source insertions. The only covariance premise is its
Gram representation; determinant bounds and the marked-tree expansion
are proved dependencies. -/
theorem firstTreeExternalCoefficient_norm_le_endpoints [Nonempty V] {m q d t : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily V (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (heven : ∀ i, Even (a.words i).length)
    (u v : Fin q → E) (hC : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (externalMonomial : Finset (Fin (2*d))) :
    ‖(monomialBasis d).coord externalMonomial
      (gaussianCovarianceJointCumulant C
        (a.insertion (gaussianPhysicalSourceVectors b w e)))‖ ≤
      (firstTreeEndpointSum a.blackVertex a.whiteVertex (C.submatrix b w) *
        ((∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖))) *
        ‖(monomialBasis d).coord externalMonomial (ExteriorAlgebra.ιMulti ℂ t e)‖ :=
  (firstTreeExternalCoefficient_norm_le C a b w e heven u v hC externalMonomial).trans
    (mul_le_mul_of_nonneg_right
      (firstTreeMarkedMajorant_le_endpoints a.blackVertex a.whiteVertex _ u v)
      (norm_nonneg _))

end TiltedIsing.Impl.RG
