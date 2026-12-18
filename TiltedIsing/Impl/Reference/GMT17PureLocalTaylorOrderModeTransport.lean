-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderGeometric
import all TiltedIsing.Impl.Reference.GMT17PureLocalLowModeTransport
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import all TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetCoefficient
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderLimit

/-! # Fixed-order transport to retained Fourier modes

The shell logarithm is multilinear at each incoming order assignment.
Its exact Fourier-mode transport uses the covariance restricted to the
incoming mode mask. This permits the centered untrimmed tests 
to be computed from retained incoming coefficients.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem siteLogTotalOrder_map {d e : ℕ} (C : Matrix (Fin e) (Fin e) ℂ)
    (B W : Fin d → Fin e → ℂ) (Y : ℕ → Algebra d) (n : ℕ) :
    let F := ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W)
    let C' := Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b
    siteLogTotalOrder C (fun q => F (Y q)) n = F (siteLogTotalOrder C' Y n) := by
  intro F C'
  simp only [siteLogTotalOrder,map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [F, C', siteMixedLogCoefficient, diagSub_map, map_smul]
  rw [gaussianCovarianceJointCumulant_map_external, referenceUV_covarianceCumulant_linear]

private theorem restrictSiteModes_siteLogTotalOrder_congr {d : ℕ}
    (S : Finset (Fin d)) (g : Fin d → ℂ) (hg : ∀ i ∉ S, g i = 0)
    {Y V : ℕ → Algebra d} (h : ∀ n, restrictSiteModes S (Y n) = restrictSiteModes S (V n))
    (n : ℕ) :
    restrictSiteModes S (siteLogTotalOrder (Matrix.diagonal g) Y n) =
      restrictSiteModes S (siteLogTotalOrder (Matrix.diagonal g) V n) := by
  have hmask (Z : ℕ → Algebra d) :
      siteLogTotalOrder (Matrix.diagonal g) (fun q => restrictSiteModes S (Z q)) n =
        restrictSiteModes S (siteLogTotalOrder (Matrix.diagonal g) Z n) := by
    have he := siteLogTotalOrder_map (Matrix.diagonal g) (modeMask S) (modeMask S) Z n
    dsimp only at he
    rw [show (Matrix.of fun i j => ∑ a, ∑ b,
      modeMask S i a * Matrix.diagonal g a b * modeMask S j b) = Matrix.diagonal g from
        siteCov_modeMask S g hg] at he
    exact he
  rw [← hmask Y, ← hmask V, funext h]

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- A complete fixed shell order agrees on the retained modes for
any mode representative of the incoming site orders. -/
theorem projectPureLocalModes_taylorSiteLogTotalOrder_eq_of_modeInput
    (c0 L : ℝ) (N : ℕ) (S : Finset (Fin (irDim c0 L))) (g : Fin (irDim c0 L) → ℂ)
    (hg : ∀ a ∉ S, g a = 0) (W : ℕ → Algebra (taylorJetDim N)) (V : ℕ → Algebra (irDim c0 L))
    (n : ℕ) :
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true) g
    let F := ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
      (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true))
    (∀ m, restrictSiteModes S (F (W m)) = restrictSiteModes S (V m)) →
    projectPureLocalModes S (taylorJetReadout c0 L N (siteLogTotalOrder C W n)) =
      projectPureLocalModes S (embedSplitModes (irDim c0 L) (siteLogTotalOrder (Matrix.diagonal g) V n)) := by
  intro C F hV
  have hmap : siteLogTotalOrder (Matrix.diagonal g) (fun m => F (W m)) n =
      F (siteLogTotalOrder C W n) :=
    siteLogTotalOrder_map (Matrix.diagonal g) _ _ W n
  have he := restrictSiteModes_siteLogTotalOrder_congr S g hg hV n
  rw [hmap] at he
  have hproject (X : Algebra (irDim c0 L)) :
      projectPureLocalModes S (embedSplitModes (irDim c0 L) X) =
        embedSplitModes (irDim c0 L) (restrictSiteModes S X) := by
    change projectPureLocalModes S (phiEmbed (ExteriorAlgebra.map
      (extSiteMap (identityModeProbe _) (identityModeProbe _)) X)) = _
    rw [projectPureLocalModes_extSiteMap, firstStepGaussianLinearGeneratorMap_identity,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
  rw [hproject]
  change projectPureLocalModes S (phiEmbed (ExteriorAlgebra.map
    (extSiteMap (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true))
    (siteLogTotalOrder C W n))) = _
  rw [projectPureLocalModes_extSiteMap]
  exact congrArg (embedSplitModes (irDim c0 L)) he

/-- The correction-free centered shell coefficient can be evaluated
from any incoming mode coefficients agreeing with the signed site
orders on the shell's low modes. This is an order-by-order identity. -/
theorem taylorCorrectionFreeShellOrder_eq_of_modeInput
    (P : GMT20Parameters) (c0 t L : ℝ) (hc : 0 < c0) (hL : 0 < L) (N k : ℕ)
    (hcorner : (2*Real.pi/c0)*(2 : ℝ)^k ≤ L)
    (i : LocalValuesComponent) (n : ℕ)
    (V : ℕ → Algebra (irDim c0 L)) :
    let S := lowShellModes c0 L k
    let z := P.pureLocalScalarRatio c0 t
    let g := P.shellCovariance c0 L k (z k)
    let f := (t : ℂ)*((L : ℂ)/N)^2
    let W m := siteRescaleEven (1+z k)⁻¹ (P.orderedTaylorHistoryOrder c0 L N z f k m) +
      if m = 0 then f • taylorJetQuartic N else 0
    let F := ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
      (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true))
    (∀ m, restrictSiteModes S (F (W m)) = restrictSiteModes S (V m)) →
    P.taylorCorrectionFreeShellOrder c0 t L N k i n =
      i.get (finiteLocalValues c0 L (taylorGridAverage c0 L N
        (embedSplitModes (irDim c0 L) (siteLogTotalOrder (Matrix.diagonal g) V (n+1))))) := by
  intro S z g f W F hV
  have hcov : ∀ a ∉ S, g a = 0 := P.shellCovariance_eq_zero_off_lowShellModes c0 hc L k (z k)
  have hproj := projectPureLocalModes_taylorSiteLogTotalOrder_eq_of_modeInput c0 L N
    S g hcov W V (n+1) hV
  have hread := congrArg (fun A => i.get (finiteLocalValues c0 L (taylorGridAverage c0 L N A))) hproj
  simp only [← projectPureLocalModes_taylorGridAverage] at hread
  rw [show S = lowShellModes c0 L k from rfl,
    finiteLocalValues_projectPureLocalModes c0 _ _
      (minimalModes_mem_lowShellModes_of_dyadic_size c0 hc hL k hcorner),
    finiteLocalValues_projectPureLocalModes c0 _ _
      (minimalModes_mem_lowShellModes_of_dyadic_size c0 hc hL k hcorner)] at hread
  exact hread

end TiltedIsing.Impl.Reference.GMT20Parameters
