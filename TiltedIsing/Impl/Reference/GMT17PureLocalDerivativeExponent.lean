-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeSites

/-!
# Exact localized step on derivative sites

The algebraic subtraction and field rescaling in the pure-local reference
recursion lift to the enlarged site algebra, where the two local vertices
are sampled polynomials. See §5.4.1 [`sec:infrared-scales`] and GMT20 Eq. (6.37)
(arXiv:1904.07526). These identities are internal.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.Grassmann TwoBlock SiteCluster

/-- The scalar field normalization acting separately on the site degrees. -/
noncomputable def siteRescaleEven {d : ℕ} (c : ℂ) : Algebra d →ₗ[ℂ] Algebra d :=
  (monomialBasis d).constr ℂ fun S => c ^ (S.card / 2) • monomialBasis d S

/-- On a homogeneous mode polynomial the normalization depends only on its degree. -/
theorem rescaleEven_of_mem_exteriorPower {m k : ℕ} (c : ℂ) (x : Alg m)
    (hx : x ∈ ⋀[ℂ]^k (Gen m)) :
    rescaleEven c x = c ^ (k / 2) • x := by
  have hz (S : Finset (Fin (4 * m))) (hS : k ≠ S.card) : (basis m).repr x S = 0 := by
    simp only [basis, Module.Basis.ExteriorAlgebra, Module.Basis.repr_reindex_apply]
    apply DirectSum.IsInternal.collectedBasis_repr_of_mem_ne
    · simpa using hS
    · exact hx
  rw [← (basis m).sum_repr x]
  simp only [map_sum, map_smul, Finset.smul_sum, rescaleEven, Module.Basis.constr_basis]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : k = S.card
  · rw [hS, smul_comm]
  · rw [hz S hS, zero_smul, zero_smul, smul_zero]

namespace GMT20Parameters

variable (c0 : ℝ)

/-- Field normalization commutes with the external readout of the derivative sites. -/
theorem derivativeReadout_siteRescaleEven (L : ℝ) (N : ℕ) (c : ℂ)
    (Y : Algebra (derivativeDim N)) :
    derivativeReadout c0 L N (siteRescaleEven c Y) =
      rescaleEven c (derivativeReadout c0 L N Y) := by
  have hdeg (S : Finset (Fin (2 * derivativeDim N))) :
      derivativeReadout c0 L N (monomialBasis (derivativeDim N) S) ∈ ⋀[ℂ]^S.card (Gen (irDim c0 L)) := by
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree]
    apply Submodule.subset_span
    rw [SiteCluster.monomialBasis_eq_ιMulti]
    simp only [derivativeReadout, AlgHom.comp_apply, phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
    exact Set.mem_range_self _
  rw [← (monomialBasis (derivativeDim N)).sum_repr Y]
  simp only [map_sum, map_smul, siteRescaleEven, Module.Basis.constr_basis]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [rescaleEven_of_mem_exteriorPower c _ (hdeg S)]

variable (P : GMT20Parameters)

/-- If the incoming potential has a derivative-site representative, the prescribed step
exponent has a representative obtained by site subtraction, normalization and quartic injection. -/
theorem pureLocalStepExponent_eq_derivativeSites_of_readout (t : ℝ) (J : ℕ) (L : ℝ) (hL : L ≠ 0)
    (N : ℕ) (hN0 : 0 < N) (hN : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (Y : Algebra (derivativeDim N)) (hY : derivativeReadout c0 L N Y = P.pureLocalPotential c0 t J L) :
    let r := limitLocalValues c0 (P.pureLocalPotential c0 t J)
    let b := ((L : ℂ) / N) ^ 2
    P.pureLocalStepExponent c0 t J L =
      substitute (derivativeReadout c0 L N
        (((t : ℂ) * b) • derivativeSiteQuartic N +
          siteRescaleEven ((1 + P.scalarRatio r)⁻¹)
            (Y - b • derivativeSiteQuadratic N r.nu r.grad -
              (r.quartic * b) • derivativeSiteQuartic N))) := by
  dsimp only
  unfold pureLocalStepExponent
  congr 1
  simp only [map_add, map_smul, derivativeReadout_siteRescaleEven]
  rw [← readout_siteLocalRemainder c0 L hL N hN0 hN, hY,
    localQuartic_eq_derivativeSiteQuartic c0 L hL N hN0 hN]
  simp only [map_smul, smul_smul]

end GMT20Parameters
end TiltedIsing.Impl.Reference
