-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalLowModeTransport

/-! # Linear symmetry of the signed site logarithm

The same change of generators acts on the fast and slow halves of the
diagonal substitution. Pulling back the fast covariance leaves the slow
change of generators on the outside of the connected expansion.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable {d e : ℕ}

/-- The convergent connected series commutes with the same change of sites. -/
theorem siteLogSum_map_site_of_summable (C : Matrix (Fin e) (Fin e) ℂ)
    (B W : Fin d → Fin e → ℂ) (Y : Algebra d)
    (hsum : ∀ U, Summable fun n => ‖(monomialBasis d).coord U
      (siteLogCoefficient (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b) Y n)‖) :
    let F := ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W)
    let C' := Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b
    siteLogSum C (F Y) = F (siteLogSum C' Y) := by
  dsimp only
  unfold siteLogSum
  rw [show siteLogCoefficient C (ExteriorAlgebra.map
      (firstStepGaussianLinearGeneratorMap B W) Y) =
      (fun n => ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W)
        (siteLogCoefficient (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b) Y n)) from
    funext (siteLogCoefficient_map C B W Y)]
  exact (map_basisTsum (monomialBasis d) (monomialBasis e)
    (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W)).toLinearMap _ hsum).symm

end TiltedIsing.Impl.Reference.SiteCluster
