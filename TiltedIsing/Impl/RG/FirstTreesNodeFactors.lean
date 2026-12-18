-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesEndpointMajorant
public import TiltedIsing.Impl.RG.CorrectGramNode
import Mathlib.Tactic

/-! # Factor the actual cumulant majorant into input-node costs

Step 3 of the proof of Proposition 5.12 [`st:first-node`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The product over occurrences is
regrouped by its original complete vertex. The fast-covariance application
uses the proved `correctGramNode`, with no Gram-bound premise.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG
open Grassmann
variable {V : Type*} [Fintype V] [LinearOrder V]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Padded residual costs at one original input vertex. No local colour
balance is imposed after integrated and external occurrences are split. -/
@[expose] noncomputable def firstTreeNodeGramWeight {q : ℕ}
    (b w : Fin q → V) (u v : Fin q → E) (x : V) : ℝ :=
  (∏ i, if b i = x then max 1 ‖u i‖ else 1) *
    ∏ j, if w j = x then max 1 ‖v j‖ else 1

/-- Regrouping occurrences by their original vertices is an equality,
so unbalanced integrated subwords introduce no additional cost. -/
theorem firstTreeNodeGramWeight_prod {q : ℕ}
    (b w : Fin q → V) (u v : Fin q → E) :
    (∏ x, firstTreeNodeGramWeight b w u v x) =
      (∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖) := by
  simp only [firstTreeNodeGramWeight, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_comm]
    simp
  · rw [Finset.prod_comm]
    simp

/-- The finite actual Berezin cumulant estimate, with a product of
input-node factors ready for the rooted support summation. -/
theorem firstTreeExternalCoefficient_norm_le_nodes [Nonempty V] {m q d t : ℕ}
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
        ∏ x, firstTreeNodeGramWeight a.blackVertex a.whiteVertex u v x) *
        ‖(monomialBasis d).coord externalMonomial (ExteriorAlgebra.ιMulti ℂ t e)‖ := by
  rw [firstTreeNodeGramWeight_prod]
  exact firstTreeExternalCoefficient_norm_le_endpoints C a b w e heven u v hC externalMonomial

/-- The fast covariance matrix for physical white positions and actual
transformed black forms. Entries are the actual Fourier kernels, rather
than a matrix defined from a Gram representation. -/
@[expose] noncomputable def firstTreeFastCovariance {m : ℕ}
    (D : FirstIntegrationCutoff) (y : Fin m → ℤ × ℤ)
    (forms : Fin m → CorrectGramBlackForm) : Matrix (Fin m) (Fin m) ℂ :=
  fun i j => correctGramCovariance D (forms j) (y i)

/-- The actual cutoff covariance admits the finite tree estimate for
every complete-even occurrence family and every external coefficient.
The same proved Gram vectors work for all inputs and all deletions. -/
theorem firstTreeFastCumulant_bound [Nonempty V] (D : FirstIntegrationCutoff) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ u₀ : ℝ, 0 < u₀ →
    ∃ (W : (ℤ × ℤ) → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace),
      CorrectGramRepresentation D Cg u₀ W B ∧
      ∀ {m q d t : ℕ}, ∀ (a : GaussianOccurrenceFamily V (q+q+t))
        (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d),
      (∀ x, Even (a.words x).length) →
      ∀ (y : Fin m → ℤ × ℤ) (forms : Fin m → CorrectGramBlackForm)
        (externalMonomial : Finset (Fin (2*d))),
      ‖(monomialBasis d).coord externalMonomial
        (gaussianCovarianceJointCumulant (firstTreeFastCovariance D y forms)
          (a.insertion (gaussianPhysicalSourceVectors b w e)))‖ ≤
        (firstTreeEndpointSum a.blackVertex a.whiteVertex
            ((firstTreeFastCovariance D y forms).submatrix b w) *
          ∏ x, firstTreeNodeGramWeight a.blackVertex a.whiteVertex
            (fun i => W (y (b i))) (fun j => B (forms (w j))) x) *
          ‖(monomialBasis d).coord externalMonomial (ExteriorAlgebra.ιMulti ℂ t e)‖ := by
  obtain ⟨Cg,hCg,hgram⟩ := correctGramNode D
  refine ⟨Cg,hCg,?_⟩
  intro u₀ hu₀
  obtain ⟨W,B,hrep,hdec⟩ := hgram u₀ hu₀
  refine ⟨W,B,hrep,?_⟩
  intro m q d t a b w e heven y forms externalMonomial
  apply firstTreeExternalCoefficient_norm_le_nodes _ a b w e heven
    (fun i => W (y (b i))) (fun j => B (forms (w j))) _ externalMonomial
  intro i j
  exact hrep.1 _ _

end TiltedIsing.Impl.RG
