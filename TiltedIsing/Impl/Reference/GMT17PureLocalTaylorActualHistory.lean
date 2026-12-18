-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCanonicalHistory
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedRestart

/-! # Actual projected history from signed inputs

The exact finite-volume logarithm identifies the canonical signed restart
with an ordered representative of the next actual potential, when the
complete input represents the actual step and its log series converges.
- convergent series and symmetries remain analytic obligations. -/

public section
noncomputable section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The canonical raw history represents each actual successor on its low
modes, under the explicit input identity and summability conditions. -/
theorem taylorRawRestartHistory_represents_actual_of_inputs
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) (t L : ℝ) (hL : 0 < L)
    (N J : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (input : ℕ → Algebra (taylorJetDim N))
    (hscalar : ∀ k < J, scalarPart (P.pureLocalPotential c0 t k L) = 0)
    (hrep : ∀ k < J, restrictSiteModes (lowShellModes c0 L k) (P.splitPureLocalStepInput c0 t k L) =
      restrictSiteModes (lowShellModes c0 L k) (ExteriorAlgebra.map
        (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
          (taylorJetProbe c0 L N true)) (input k)))
    (htrans : ∀ k < J, ∀ a, taylorJetTranslate a (input k) = input k)
    (hchiral : ∀ k < J, ∀ u, siteScaleBy (taylorJetChiralWeight u) (input k) = input k)
    (hsum : ∀ k < J, ∀ U, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord U
      (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.pureLocalStepCovariance c0 t k L)) (input k) n)‖) :
    ∀ k < J, ∃ r : LocalValues,
      projectPureLocalModes (lowShellModes c0 L (k+1)) (P.pureLocalPotential c0 t (k+1) L) =
        projectPureLocalModes (lowShellModes c0 L (k+1))
          (taylorJetReadout c0 L N (P.taylorRawRestartHistory c0 L N
            (P.pureLocalScalarRatio c0 t) input (k+1)) + localValuesPolynomial c0 L r) := by
  intro k hk
  obtain ⟨_, r, hr⟩ := P.pureLocalPotential_succ_eq_averagedOrderedLocal_of_summable
    c0 hc t k hL hN hgrid (hscalar k hk) (input k) (hrep k hk)
    (htrans k hk) (hchiral k hk) (hsum k hk)
  have htrim (Z : Algebra (taylorJetDim N)) :
      taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
        (Z - algebraMap ℂ (Algebra (taylorJetDim N)) ((monomialBasis (taylorJetDim N)).coord ∅ Z)) =
      taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false Z := by
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, taylorTrimLinearOrdered_one, smul_zero, sub_zero]
  refine ⟨r, ?_⟩
  simpa only [taylorRawRestartHistory, pureLocalStepCovariance, htrim] using hr

/-- The complete input associated with a raw representative and its local
coefficients, including the prescribed quartic and local correction. -/
@[expose] def taylorActualCompleteInput (P : GMT20Parameters) (c0 t L : ℝ) (N : ℕ)
    (raw : ℕ → Algebra (taylorJetDim N)) (r : ℕ → LocalValues) (k : ℕ) :
    Algebra (taylorJetDim N) :=
  ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N +
    siteRescaleEven (1 + P.pureLocalScalarRatio c0 t k)⁻¹
      (raw k + taylorJetLocalPolynomial L N
        (localValuesDifference (r k) (limitLocalValues c0 (P.pureLocalPotential c0 t k))))

/-- A compatible raw prefix supplies the exact complete-input identity at
every step, and hence the successor of its canonical restart represents the
actual potential. Symmetry and summability are stated on those inputs. -/
theorem taylorActualCompleteInput_successors_of_prefix
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) (t L : ℝ) (hL : 0 < L)
    (N J : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (raw : ℕ → Algebra (taylorJetDim N)) (r : ℕ → LocalValues)
    (hscalar : ∀ k < J, scalarPart (P.pureLocalPotential c0 t k L) = 0)
    (hsplit : ∀ k < J, projectPureLocalModes (lowShellModes c0 L k) (P.pureLocalPotential c0 t k L) =
      projectPureLocalModes (lowShellModes c0 L k)
        (taylorJetReadout c0 L N (raw k) + localValuesPolynomial c0 L (r k)))
    (htrans : ∀ k < J, ∀ a, taylorJetTranslate a (P.taylorActualCompleteInput c0 t L N raw r k) =
      P.taylorActualCompleteInput c0 t L N raw r k)
    (hchiral : ∀ k < J, ∀ u, siteScaleBy (taylorJetChiralWeight u) (P.taylorActualCompleteInput c0 t L N raw r k) =
      P.taylorActualCompleteInput c0 t L N raw r k)
    (hsum : ∀ k < J, ∀ U, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord U
      (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.pureLocalStepCovariance c0 t k L)) (P.taylorActualCompleteInput c0 t L N raw r k) n)‖) :
    ∀ k < J, ∃ r' : LocalValues,
      projectPureLocalModes (lowShellModes c0 L (k+1)) (P.pureLocalPotential c0 t (k+1) L) =
        projectPureLocalModes (lowShellModes c0 L (k+1))
          (taylorJetReadout c0 L N (P.taylorRawRestartHistory c0 L N
            (P.pureLocalScalarRatio c0 t) (P.taylorActualCompleteInput c0 t L N raw r) (k+1)) +
              localValuesPolynomial c0 L r') := by
  apply P.taylorRawRestartHistory_represents_actual_of_inputs c0 hc t L hL N J hN hgrid
    (P.taylorActualCompleteInput c0 t L N raw r) hscalar _ htrans hchiral hsum
  intro k hk
  exact P.splitPureLocalStepInput_eq_taylor_of_projected_decomposition c0 t k hL hN hgrid
    (raw k) (r k) (hsplit k hk)

end TiltedIsing.Impl.Reference.GMT20Parameters
end
