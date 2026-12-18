-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstIntegrationNorm
public import TiltedIsing.Impl.RG.TruncatedExpectationExternalBlocks
import Mathlib.Tactic

/-! # Scalar transport for one endpoint under successive Gaussian integrations -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG Lozenge Dimers

noncomputable section

/-- The exact linear-in-insertion update in one shell. The denominator is
the same zero-source Gaussian output used for that shell. The algebra map
embeds the incoming generators into the shell and the retained generators. -/
def witnessEndpointGaussianStep {d n e : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (ι : Algebra d →ₐ[ℂ] GaussianExternalAlgebra n e)
    (W : GaussianExternalAlgebra n e) (Q : Algebra d) : Algebra e :=
  Ring.inverse (externalCovarianceFunctional C W) *
    externalCovarianceFunctional C (ι Q * W)

/-- The shell carries a scalar already extracted from the marked endpoint
and integrates the rest against the fixed zero-source weight. -/
theorem witnessEndpointGaussianStep_add_scalar {d n e : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (ι : Algebra d →ₐ[ℂ] GaussianExternalAlgebra n e)
    (W : GaussianExternalAlgebra n e) (hW : IsUnit (externalCovarianceFunctional C W))
    (Q : Algebra d) (s : ℂ) :
    witnessEndpointGaussianStep C ι W (Q + s • 1) =
      witnessEndpointGaussianStep C ι W Q + s • 1 := by
  simp only [witnessEndpointGaussianStep, map_add, map_smul, map_one, add_mul, smul_mul_assoc,
    one_mul, mul_add, mul_smul_comm, Ring.inverse_mul_cancel _ hW]

/-- The scalar present before the first shell is bounded by the anchored
norm in eq. (5.60) [`eq:single-insertion-norm`], uniformly in the support. -/
theorem witnessEndpoint_initialScalar_le {T : RGTorusShape} {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis)) {a c : ℝ}
    (hc : 0 ≤ c) (x : QuotientHexVertex (rgPeriodLattice T.basis)) (Q : Algebra d) :
    ‖(monomialBasis d).coord ∅ Q‖ ≤ singleInsertionNorm out a c x Q := by
  unfold singleInsertionNorm
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

/-- At shell J, the scalar of a single endpoint is the input scalar plus
the constants created by the first J shells (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). The full endpoint and its zero-constant part use the same
normalized Gaussian step, with changing retained dimensions allowed. -/
theorem witnessEndpointGaussian_scalarShells
    (d n : ℕ → ℕ)
    (C : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℂ)
    (ι : ∀ j, Algebra (d j) →ₐ[ℂ] GaussianExternalAlgebra (n j) (d (j+1)))
    (W : ∀ j, GaussianExternalAlgebra (n j) (d (j+1)))
    (hW : ∀ j, IsUnit (externalCovarianceFunctional (C j) (W j)))
    (Q R : ∀ j, Algebra (d j))
    (hQ : ∀ j, Q (j+1) = witnessEndpointGaussianStep (C j) (ι j) (W j) (Q j))
    (hR₀ : R 0 = Q 0 - ((monomialBasis (d 0)).coord ∅ (Q 0)) • 1)
    (hR : ∀ j, let next := witnessEndpointGaussianStep (C j) (ι j) (W j) (R j)
      R (j+1) = next - ((monomialBasis (d (j+1))).coord ∅ next) • 1) :
    ∀ J, let s := (monomialBasis (d 0)).coord ∅ (Q 0) +
      (∑ j ∈ Finset.range J, ((monomialBasis (d (j+1))).coord ∅
        (witnessEndpointGaussianStep (C j) (ι j) (W j) (R j))))
      Q J = R J + s • 1 ∧ (monomialBasis (d J)).coord ∅ (R J) = 0 := by
  have hscalar (m : ℕ) (u : ℂ) : (monomialBasis m).coord ∅ (u • 1) = u := by
    rw [map_smul, ← monomialBasis_empty m, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp
  intro J
  induction J with
  | zero =>
    dsimp
    rw [add_zero, hR₀, sub_add_cancel, map_sub, hscalar, sub_self]
    exact ⟨rfl, rfl⟩
  | succ J ih =>
    dsimp only at ih ⊢
    rw [hQ, ih.1, witnessEndpointGaussianStep_add_scalar _ _ _ (hW J), hR,
      Finset.sum_range_succ]
    constructor
    · simp only [add_smul, sub_eq_add_neg, neg_smul]
      abel
    · rw [map_sub, hscalar, sub_self]

end

end TiltedIsing.Impl.Transfer
