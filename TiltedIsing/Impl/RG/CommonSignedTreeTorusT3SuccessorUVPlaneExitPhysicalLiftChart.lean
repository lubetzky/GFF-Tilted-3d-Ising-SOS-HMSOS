-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneSupportChart
import Mathlib.Tactic

/-! # The section lift is the geometric window emission in the support chart

The parent theorem of the independent plane writes its lift as
`firstStepGaussianLinearGeneratorMap B₀ W₀` with
`B₀ i j = u * K (s i - site j)`, `W₀ i j = u⁻¹ * K (site j - s i)` and
`site j = - firstTreeWindowSite sites b j`. This file shows that this lift is
`uvUnaryPlaneWindowEmit` for the chart `uvPlaneChartInv sites`, the inverse of
`uvPlaneSupportSites`, so that the raw plane with the support chart is the raw plane of the parent
theorem.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

/-- The enumeration whose support chart is the given one. -/
@[expose] def uvPlaneChartInv (sites : ℕ ≃ HexCoord) : ℕ ≃ HexCoord :=
  sites.trans ((Equiv.neg HexCoord).trans torusFirstStepModeCoordinates.toEquiv.symm)

theorem uvPlaneSupportSites_uvPlaneChartInv (sites : ℕ ≃ HexCoord) :
    uvPlaneSupportSites (uvPlaneChartInv sites) = sites := by
  ext k <;> simp [uvPlaneSupportSites, uvPlaneChartInv, torusFirstStepModeCoordinates]

theorem torusFirstStepModeCoordinates_firstTreeWindowSite_chartInv (sites : ℕ ≃ HexCoord) (d : ℕ)
    (j : Fin d) :
    torusFirstStepModeCoordinates (firstTreeWindowSite (uvPlaneChartInv sites) d j) =
      -firstTreeWindowSite sites d j := by
  simp [firstTreeWindowSite, uvPlaneChartInv]

/-- The lift of the parent theorem is the geometric window emission of the inverse chart. -/
theorem uvUnaryPlaneWindowEmit_chartInv_eq {n d : ℕ} (site : Fin n → Pt) (sites : ℕ ≃ HexCoord)
    (u : ℂ) (kernel : Pt → ℂ) :
    uvUnaryPlaneWindowEmit (d := d) site (uvPlaneChartInv sites) u kernel =
      firstStepGaussianLinearGeneratorMap
        (fun (i : Fin n) (j : Fin d) => u * kernel (site i - -firstTreeWindowSite sites d j))
        (fun (i : Fin n) (j : Fin d) => u⁻¹ * kernel (-firstTreeWindowSite sites d j - site i)) := by
  unfold uvUnaryPlaneWindowEmit
  simp only [torusFirstStepModeCoordinates_firstTreeWindowSite_chartInv]

end TiltedIsing.Impl.RG.Packet3
