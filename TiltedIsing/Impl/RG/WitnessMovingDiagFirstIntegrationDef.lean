-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegrationUniform
public import TiltedIsing.Impl.RG.CoefficientRgMarkedEnvelopeStatement
import Mathlib.Tactic

/-! # The compact moving first-integration bound on the diagonal slices -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- `WitnessMovingFirstIntegrationCompactBound` with the slice `F.slice β` and the marked
envelope `m.slice β` inside the eventual quantifier; the constants `a, C, rate` precede `β`. -/
def WitnessMovingFirstIntegrationCompactBoundDiag
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (m : CoefficientRgMarkedEnvelopeFamily F)
    (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily) (cut : K → TorusFirstStepCutoff)
    (c : ℝ) : Prop :=
  ∃ a C rate : ℝ, 0 < a ∧ 0 < C ∧ 0 < rate ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange, ∃ N : ℕ,
      ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (F.slice β).parameterRange) (T : RGTorusShape)
        (hT : T ∈ (F.slice β).tori), N ≤ T.scale →
        ∀ (w : K) (z : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar)
          (y : Fin 3 → ℂ), IsUnitTwist y →
        ∀ (d : ℕ) (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
          IsUnit (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T (family w) z y)
            (NormedSpace.exp (witnessSpatialInteraction (F.slice β) β ξ hT (cut w) y c out))) ∧
          (∀ U, Summable (fun j => ‖(monomialBasis d).coord U
            (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
              (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T (family w) z y))
              (witnessSpatialInteraction (F.slice β) β ξ hT (cut w) y c out)) j)‖)) ∧
          WitnessMovingOrdinaryTupleSummable (F.slice β) β ξ hT (family w) z (cut w) y c out ∧
          ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
            singleInsertionNorm out a c x
              (witnessMovingUnitSpatialKernel (F.slice β) (m.slice β) β hβ ξ hξ T hT x s hs
                (family w) z (cut w) y c out) ≤
              C * Real.exp (-rate * max (s : ℝ) ((F.slice β).fatSize β))

end TiltedIsing.Impl.RG.Weak51
