-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFastPlaneTags
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionQuartetMask
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedPolynomialReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterAllocatedSiteMass

/-! # Dimension-generic BBF equations for principal circle readback -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

/-- Transport a covariance matrix along an equivalence of its finite
index sets. The source dimension stays an explicit variable. -/
@[expose] def principalCircleMatrixTransport {α : Type*} {n m : ℕ}
    (e : Fin n ≃ Fin m) (C : Matrix (Fin n) (Fin n) α) :
    Matrix (Fin m) (Fin m) α := fun i j => C (e.symm i) (e.symm j)

theorem principalCircleMatrixTransport_refl {α : Type*} {n : ℕ}
    (C : Matrix (Fin n) (Fin n) α) :
    principalCircleMatrixTransport (Equiv.refl (Fin n)) C = C := by
  ext i j
  rfl

theorem principalCircleRefl_symm_comp {n m : ℕ} (b : Fin m → Fin n) :
    (Equiv.refl (Fin n)).symm ∘ b = b := by
  funext i
  rfl

/-- The tested forest polynomial, expanded at a variable matrix dimension.
This equation is kept separate from any torus-cardinality specialization. -/
theorem uvTestedForestPolynomial_eq_expanded
    {V : Type*} [Fintype V] [LinearOrder V] {n ne d : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin n → V)
    (hist : ContractionHistory n S.toList.length) (factor : ℂ)
    (endpoint : Fin ne → ℂ)
    (CP : Matrix (Fin n) (Fin n) (Polynomial ℂ)) (R : Fin d → Polynomial ℂ) :
    uvTestedForestPolynomial S b w hist factor endpoint CP R =
      Polynomial.C (factor * ∏ v, endpoint v) *
        (∏ j, CP (jetKernelOneStepHistoryBlackEmbedding hist j)
          (jetKernelOneStepHistoryWhiteEmbedding hist j)) *
        (∑ σ : Equiv.Perm (Fin (n - S.toList.length)),
          Polynomial.C ((σ.sign : ℂ) * uvResidualPermutationIntegral S b w hist σ) *
            ∏ j, CP (contractionResidualBlack hist (σ j))
              (contractionResidualWhite hist j)) *
        ∏ l, R l := by
  rfl

/-- The outer BBF product is the explicit product of its scalar,
selected-line and residual factors, for any matrix dimension. -/
theorem outerBBFProduct_eq_expanded
    {V : Type*} [Fintype V] [LinearOrder V] {n ne : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin n → V)
    (hist : ContractionHistory n S.toList.length) (factor : ℂ)
    (endpoint : Fin ne → ℂ) (C : Matrix (Fin n) (Fin n) ℂ) :
    outerBBFProduct S b w hist factor endpoint C =
      factor * (∏ v, endpoint v) * contractionCovarianceProduct C hist *
        outerResidualIntegral S b w hist C := by
  rfl

end TiltedIsing.Impl.RG.Packet3
