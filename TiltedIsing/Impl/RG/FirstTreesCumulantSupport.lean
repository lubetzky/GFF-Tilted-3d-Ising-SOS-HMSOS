-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSupportProducts
public import TiltedIsing.Impl.RG.FirstTreesNodeFactors
import Mathlib.Tactic

/-! # Actual Berezin cumulants bounded by physical support trees

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The left side is a coefficient of the actual Gaussian
Berezin cumulant of complete-even input words. The right side is the
physical support-tree product used by the global labelled summation.
Signs, residual determinant integrals and independent endpoint
overcounts are all handled by proved dependencies.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann

theorem firstTreeEndpointSum_nonneg {V : Type*} [Fintype V] [LinearOrder V]
    {q : ℕ} (b w : Fin q → V) (C : Matrix (Fin q) (Fin q) ℂ) :
    0 ≤ firstTreeEndpointSum b w C := by
  unfold firstTreeEndpointSum
  simp only [Finset.prod_map_toList]
  exact Finset.sum_nonneg (fun S hS =>
    Finset.prod_nonneg (fun e he => firstTreeEdgeWeight_nonneg e b w C))

/-- A scalar coefficient with the finite endpoint bound inherits the
physical support-tree estimate. -/
theorem firstTreeCoefficient_support_bound_of_endpoint_bound
    {X : Type*} {r q : ℕ} (z : ℂ) (A : ℝ)
    (b w : Fin q → Fin (r+1)) (C : Matrix (Fin q) (Fin q) ℂ)
    (hz : ‖z‖ ≤ firstTreeEndpointSum b w C * A)
    (black white : Fin q → X) (support : Fin (r+1) → Finset X)
    (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
    (hb : Function.Injective (fun i => (b i,black i)))
    (hw : Function.Injective (fun j => (w j,white j)))
    (hblack : ∀ i, black i ∈ support (b i))
    (hwhite : ∀ j, white j ∈ support (w j))
    (hC : ∀ i j, ENNReal.ofReal ‖C i j‖ ≤ k (black i) (white j)) :
    ENNReal.ofReal ‖z‖ ≤ ENNReal.ofReal A *
      ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
          (support (firstTreeLabelledParent S j)) (support j.succ) := by
  have ht := firstTreeEndpointSum_le_supportProducts b w C black white support k hsymm
    hb hw hblack hwhite hC
  apply (ENNReal.ofReal_le_ofReal hz).trans
  rw [ENNReal.ofReal_mul (firstTreeEndpointSum_nonneg b w C)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right ht
    (bot_le : 0 ≤ ENNReal.ofReal A)

section Coefficient

variable {r m q d t : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
variable (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
variable (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
variable (u v : Fin q → CorrectGramSpace)
variable (externalMonomial : Finset (Fin (2*d)))

/-- The actual connected coefficient, extracted from the normalized
Gaussian Berezin cumulant. -/
@[expose] noncomputable def firstTreeActualExternalCoefficient : ℂ :=
  (monomialBasis d).coord externalMonomial
    (gaussianCovarianceJointCumulant C
      (a.insertion (gaussianPhysicalSourceVectors b w e)))

/-- Completed node factors and the norm of the actual external word. -/
@[expose] noncomputable def firstTreeActualExternalCost : ℝ :=
  (∏ i, firstTreeNodeGramWeight a.blackVertex a.whiteVertex u v i) *
    ‖(monomialBasis d).coord externalMonomial (ExteriorAlgebra.ιMulti ℂ t e)‖

/-- The named actual coefficient has the completed endpoint estimate. -/
theorem firstTreeActualExternalCoefficient_endpoint_bound
    (heven : ∀ i, Even (a.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ) :
    ‖firstTreeActualExternalCoefficient C a b w e externalMonomial‖ ≤
      firstTreeEndpointSum a.blackVertex a.whiteVertex (C.submatrix b w) *
        firstTreeActualExternalCost a e u v externalMonomial := by
  exact (firstTreeExternalCoefficient_norm_le_nodes C a b w e heven u v hgram externalMonomial).trans_eq
    (mul_assoc _ _ _)

variable {X : Type*}
variable (black white : Fin q → X) (support : Fin (r+1) → Finset X)
variable (k : X → X → ℝ≥0∞) (hsymm : ∀ x y, k x y = k y x)
variable (hb : Function.Injective (fun i => (a.blackVertex i,black i)))
variable (hw : Function.Injective (fun j => (a.whiteVertex j,white j)))
variable (hblack : ∀ i, black i ∈ support (a.blackVertex i))
variable (hwhite : ∀ j, white j ∈ support (a.whiteVertex j))
variable (hC : ∀ i j, ENNReal.ofReal ‖C (b i) (w j)‖ ≤ k (black i) (white j))

include hsymm hb hw hblack hwhite hC

/-- The actual coefficient of the complete-even Berezin cumulant is
bounded by the physical support-tree product. -/
theorem firstTreeExternalCoefficient_le_supportProducts
    (heven : ∀ i, Even (a.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ) :
    ENNReal.ofReal ‖firstTreeActualExternalCoefficient C a b w e externalMonomial‖ ≤
      ENNReal.ofReal (firstTreeActualExternalCost a e u v externalMonomial) *
      ∑ S : {S : Finset (ForestPair (Fin (r+1))) // S ∈ wickSpanningTrees},
        ∏ j : Fin r, firstTreeSupportEdge (fun x y => 2*k x y)
          (support (firstTreeLabelledParent S j)) (support j.succ) := by
  exact firstTreeCoefficient_support_bound_of_endpoint_bound
    (firstTreeActualExternalCoefficient C a b w e externalMonomial)
    (firstTreeActualExternalCost a e u v externalMonomial)
    a.blackVertex a.whiteVertex (C.submatrix b w)
    (firstTreeActualExternalCoefficient_endpoint_bound C a b w e u v externalMonomial heven hgram)
    black white support k hsymm hb hw hblack hwhite hC

end Coefficient

end TiltedIsing.Impl.RG
