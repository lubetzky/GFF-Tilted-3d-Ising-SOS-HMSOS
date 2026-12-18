-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSignedModeGraphs
public import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedVacuum
public import TiltedIsing.Impl.Reference.C3AnnularLogPolarization
public import TiltedIsing.Impl.RG.DensityTransferTwoMarkCoefficients
public import TiltedIsing.Impl.RG.ReferenceUVPartitionDerivatives
import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
import Mathlib.Tactic

/-! # The native external-site split used by the receiving graph adapter -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MvPowerSeries TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TiltedIsing.Impl.Reference.SiteCluster
  TiltedIsing.Impl.Reference.TwoBlock

private theorem firstStepGaussianLinearGeneratorMap_identity (m : ℕ) :
    firstStepGaussianLinearGeneratorMap (identityModeProbe m) (identityModeProbe m) =
      (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m) := by
  refine (Pi.basisFun ℂ (Fin (2 * m))).ext fun j => ?_
  rw [firstStepGaussianLinearGeneratorMap, Module.Basis.constr_basis, LinearMap.id_apply,
    Pi.basisFun_apply]
  by_cases h : j.val < m
  · simp only [h, dite_true, identityModeProbe, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, blackVector]
    rfl
  · simp only [h, dite_false, identityModeProbe, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, whiteVector]
    congr 1
    apply Fin.ext
    simp
    omega

/-- The native source splits as a site diagonal followed by the external mode relabelling.
The second block carries `extSiteMap`; it is not generally the unchanged site diagonal. -/
theorem nativeReceivingSplit_substitutedSite (m : ℕ) (W : Grassmann.Algebra m) :
    let Q := extSiteMap (identityModeProbe m) (identityModeProbe m)
    splitAlg (substitute (phiEmbed (ExteriorAlgebra.map Q W))) =
      ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prodMap Q)
        (SiteCluster.diagSub m W) := by
  dsimp
  simpa only [firstStepGaussianLinearGeneratorMap_identity] using
    SiteCluster.splitAlg_substitute_phiEmbed_map
      (identityModeProbe m) (identityModeProbe m) W

theorem nativeReceivingTwoMarkLogCoeff_eq_relabelledSiteGraphs_of_inputs
    (m r : ℕ) (G : Fin m → ℂ)
    (A : Option (Fin 2) → Grassmann.Algebra.even (2*m))
    (W : Fin (r+2) → Grassmann.Algebra m)
    (hPrepared : ∀ i : Fin (r+2),
      nativeReceivingTwoBlockEvenSplitReindexed m
        (Fin.addCases (fun _ : Fin r => A none) (fun k : Fin 2 => A (some k)) i) =
          ExteriorAlgebra.map
            ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prodMap
              (extSiteMap (identityModeProbe m) (identityModeProbe m)))
            (SiteCluster.diagSub m (W i)))
    (hEven : ∀ i S, (monomialBasis m).repr (W i) S ≠ 0 → Even S.card) :
    let Q := extSiteMap (identityModeProbe m) (identityModeProbe m)
    let F : Grassmann.Algebra.even (2*m) →ₐ[ℂ] GaussianExternalAlgebra m m :=
      nativeReceivingTwoBlockEvenSplitReindexed m
    let hF := nativeReceivingTwoBlockEvenSplitReindexed_even m
    let C := Matrix.diagonal G
    let E := packet7C3EvenExpectation C F hF
    let Z := referenceUV_exponentialPartition E A
    let a : Option (Fin 2) →₀ ℕ :=
      Finsupp.single none r + Finsupp.single (some 0) 1 + Finsupp.single (some 1) 1
    (coeff a (referenceUV_formalSourceLog Z)).val =
      (((r+2).factorial : ℂ) * (r.factorial : ℂ)⁻¹) •
        ExteriorAlgebra.map Q
          (∑ U : Fin (r+2) → Finset (Fin (2*m)),
            (((r+2).factorial : ℂ)⁻¹ *
              ∏ i, (monomialBasis m).repr (W i) (U i)) •
              ∑ E' : BalancedWickChoice (genBlack ∘ tupleGen U),
                balancedWickGraphPolynomial C (tupleFamily U) E'
                  (genSite ∘ tupleGen U) (genSite ∘ tupleGen U)
                  (fun o => Pi.single (tupleGen U o) 1)) := by
  classical
  intro Q F hF C E Z a
  have hlog :
      (coeff a (referenceUV_formalSourceLog Z)).val =
        (r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C
          (fun i : Fin (r+2) => F
            (Fin.addCases (fun _ : Fin r => A none) (fun k : Fin 2 => A (some k)) i)) := by
    simpa only [F, hF, C, E, Z, a] using
      nativeReceivingTwoMarkLogCoeff_eq_cumulant_reindexed m r G A
  have hInputs :
      (fun i : Fin (r+2) => F
        (Fin.addCases (fun _ : Fin r => A none) (fun k : Fin 2 => A (some k)) i)) =
        (fun i => ExteriorAlgebra.map
          ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prodMap Q)
          (SiteCluster.diagSub m (W i))) := funext hPrepared
  have hratio :
      (coeff a (referenceUV_formalSourceLog Z)).val =
        (((r+2).factorial : ℂ) * (r.factorial : ℂ)⁻¹) •
          ExteriorAlgebra.map Q (SiteCluster.siteMixedLogCoefficient C W) := by
    calc
      _ = (r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C
            (fun i : Fin (r+2) => F
              (Fin.addCases (fun _ : Fin r => A none) (fun k : Fin 2 => A (some k)) i)) := hlog
      _ = (r.factorial : ℂ)⁻¹ • ExteriorAlgebra.map Q
            (gaussianCovarianceJointCumulant C
              (fun i : Fin (r+2) => SiteCluster.diagSub m (W i))) := by
          rw [hInputs, gaussianCovarianceJointCumulant_map_external]
      _ = (((r+2).factorial : ℂ) * (r.factorial : ℂ)⁻¹) •
            ExteriorAlgebra.map Q (SiteCluster.siteMixedLogCoefficient C W) := by
          rw [SiteCluster.siteMixedLogCoefficient, map_smul, smul_smul]
          have hn : (r.factorial : ℂ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero r
          have hN : ((r+2).factorial : ℂ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero (r+2)
          congr 1
          field_simp
  rw [hratio, SiteCluster.siteMixedLogCoefficient_eq_signedWickGraphs_of_even_inputs C W hEven]

end TiltedIsing.Impl.Reference.Packet7R1

end
