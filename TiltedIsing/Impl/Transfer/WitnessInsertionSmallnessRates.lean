-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessInsertionSmallnessCore
public import TiltedIsing.Impl.Transfer.WitnessMarkedTreeFinite
import TiltedIsing.Impl.RG.TorusFirstTreesActualStencilRows
import Mathlib.Tactic

/-! # Marked kernel bound from real node rates -/

public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers TiltedIsing.Impl.RG
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach
noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Conditional marked-tree bound with real-valued rate bounds. The marked bound `m`
may be any positive upper bound, even if the actual marked activity is zero. -/
theorem witnessUnitSpatialKernel_norm_le_of_real_rates {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s' : ℕ) (hs' : 1 ≤ s')
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1)
    (hy2 : ‖y 2‖ = 1)
    (sp : WitnessSlotSplit D marked β hβ ξ hξ T hT x s' hs' cut y)
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 < c)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (Cg u₀ : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation cut.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u₀ W B)
    (u b m o G : ℝ) (hu : 0 < u) (hb : 0 < b) (hm : 0 < m)
    (ho0 : 0 ≤ o) (hob : o ≤ b) (hG : 0 ≤ G) (hsmall : 16 * G * b ≤ u)
    (hrow : ∀ a, (∑' b, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2 * s)
        (torusFirstStepActualFastPhysicalValue cut.cutoff y) a b) ≤ ENNReal.ofReal G)
    (ho : ∀ z, (∑' P, if z ∈ rgTorusPatternSupport P then
        sp.ordPlace s ε c W B P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
          (rgTorusPatternSupport P) else 0) ≤ ENNReal.ofReal o)
    (hmrate : (∑' P, sp.markPlace s ε c W B P * TiltedIsing.Impl.rootedTreeExpWeight
        (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤ ENNReal.ofReal m)
    (hunit : IsUnit (externalCovarianceFunctional
      (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out)))) :
    ENNReal.ofReal (singleInsertionNorm out s c x
      (witnessUnitSpatialKernel D marked β hβ ξ hξ T hT x s' hs' cut y c out)) ≤
      ENNReal.ofReal (4 * m) := by
  have hl0 : ENNReal.ofReal (b / m) ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (div_pos hb hm)).ne'
  exact (witnessUnitSpatialKernel_norm_le_of_rates D marked β hβ ξ hξ T hT x s' hs'
    cut y hy0 hy1 hy2 sp s ε c hs hε hc out Cg u₀ W B hrep u hu
    (ENNReal.ofReal G) (ENNReal.ofReal o) (ENNReal.ofReal m) (ENNReal.ofReal (b / m))
    hl0 ENNReal.ofReal_ne_top hrow ho hmrate
    (witnessMarkedTreeDenominator_ne_top_of_rates b m o G u hb hm ho0 hob hG hu hsmall)
    hunit).trans (witnessMarkedTreeENNRealBound_of_rates b m o G u hb hm ho0 hob hG hu hsmall)

set_option backward.isDefEq.respectTransparency false in
/-- The conditional real-valued form of the marked-tree estimate. -/
theorem witnessUnitSpatialKernel_real_norm_le_of_rates {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s' : ℕ) (hs' : 1 ≤ s')
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1)
    (hy2 : ‖y 2‖ = 1)
    (sp : WitnessSlotSplit D marked β hβ ξ hξ T hT x s' hs' cut y)
    (s ε c : ℝ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (hc : 0 < c)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (Cg u₀ : ℝ)
    (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation cut.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u₀ W B)
    (u b m o G : ℝ) (hu : 0 < u) (hb : 0 < b) (hm : 0 < m)
    (ho0 : 0 ≤ o) (hob : o ≤ b) (hG : 0 ≤ G) (hsmall : 16 * G * b ≤ u)
    (hrow : ∀ a, (∑' b, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2 * s)
        (torusFirstStepActualFastPhysicalValue cut.cutoff y) a b) ≤ ENNReal.ofReal G)
    (ho : ∀ z, (∑' P, if z ∈ rgTorusPatternSupport P then
        sp.ordPlace s ε c W B P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal u)
          (rgTorusPatternSupport P) else 0) ≤ ENNReal.ofReal o)
    (hmrate : (∑' P, sp.markPlace s ε c W B P * TiltedIsing.Impl.rootedTreeExpWeight
        (ENNReal.ofReal u) (rgTorusPatternSupport P)) ≤ ENNReal.ofReal m)
    (hunit : IsUnit (externalCovarianceFunctional
      (torusFirstTreesPhysicalSiteCovariance T cut.cutoff y)
      (NormedSpace.exp (witnessSpatialInteraction D β ξ hT cut y c out)))) :
    singleInsertionNorm out s c x
      (witnessUnitSpatialKernel D marked β hβ ξ hξ T hT x s' hs' cut y c out) ≤ 4 * m := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 4 * m)).mp
  exact witnessUnitSpatialKernel_norm_le_of_real_rates D marked β hβ ξ hξ T hT x s' hs'
    cut y hy0 hy1 hy2 sp s ε c hs hε hc out Cg u₀ W B hrep u b m o G hu hb hm
    ho0 hob hG hsmall hrow ho hmrate hunit

end
end TiltedIsing.Impl.Transfer
