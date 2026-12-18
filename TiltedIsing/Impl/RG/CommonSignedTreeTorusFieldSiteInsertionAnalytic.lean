-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteInsertion
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import Mathlib.Tactic

/-! # Source analyticity on the original site insertion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical FirstSourceGaussianBanach

attribute [local instance] uvExternalTopologicalAdd uvExternalBoundedSMul uvExternalContinuousSMul

/-- The finite bare input is entire in the original source coordinates. -/
theorem physicalTorusUVBareSiteInsertion_analyticAt
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (J : Finset (RGTorusEdgeOrbit T))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E) :
    AnalyticAt ℂ (fun Y => physicalTorusUVBareSiteInsertion F β ξ hT cut y J
      (torusFirstStepProjectSources T E Y)) X := by
  unfold physicalTorusUVBareSiteInsertion
  apply Finset.analyticAt_fun_sum
  intro p _
  have hfactor : AnalyticAt ℂ (fun Y : CoefficientRgFiniteSource E =>
      torusFirstTreesInputSourceFactor (torusFirstStepProjectSources T E Y) p) X := by
    cases p with
    | inl P =>
      simp only [torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier]
      exact P.val.analyticAt_fun_prod fun a _ => (projectedSource_analyticAt a X).cexp'
    | inr e =>
      exact (projectedSource_analyticAt e.val X).cexp'.sub analyticAt_const
  let P := torusFirstTreesInputPattern p
  let W : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
    ((torusFirstTreesPatternWord P).map fun q =>
      ExteriorAlgebra.ι ℂ (if q.2 = 0 then whiteVector q.1 else blackVector q.1)).prod
  let L : ℂ →L[ℂ] Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
    (LinearMap.id.smulRight W).toContinuousLinearMap
  have hcoef := (analyticAt_const (v := torusFirstTreesPatchInputSign P)).fun_mul
    ((analyticAt_const (v := torusFirstTreesInputBaseScalar F β ξ hT cut.cutoff.weights y p)).fun_mul hfactor)
  exact (L.analyticAt _).comp hcoef

end TiltedIsing.Impl.RG.Packet3

