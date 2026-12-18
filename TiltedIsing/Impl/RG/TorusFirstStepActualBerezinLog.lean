-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepActualFastLog
public import TiltedIsing.Impl.RG.TorusFirstStepFastCarrierRestriction
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # The spatial connected logarithm in the actual Berezin integral -/

public section
open Classical Filter
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-- The strict fast Gaussian gives the same retained polynomial as the
full diagonal fast covariance. In both presentations the slow
quadratic factor is the one on the positive-cutoff modes. -/
theorem torusFirstStep_normalizedFast_restrict {T : RGTorusShape}
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (X : Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    let χ := torusFirstStepConvolutionCutoff T D y
    let μ := torusFirstStepConvolutionSymbol T D y
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let m := Fintype.card (FirstStepConvolutionFast χ)
    let k := Fintype.card (TorusFirstTreesSlowModeIndex T D y)
    let Q := bilinearExp k (torusFirstTreesActualSlowModeKernel D y)
    firstStepGaussianConvolutionPartial m k (firstStepConvolutionFastCovariance μ χ)
      (firstStepConvolutionSubstitution χ X) *
        bilinearExp k (firstStepConvolutionSlowKernel μ χ) =
      firstStepGaussianConvolutionPartial n k (torusFirstTreesActualFastModeCovariance D y)
        (ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift D y) X *
          ExteriorAlgebra.map (torusFirstTreesSlowExteriorLift (n := n) (k := k)) Q) := by
  intro χ μ n m k Q
  let g (i : Fin n) := ((1 - χ i : ℝ) : ℂ) / μ i
  have hg (i : Fin n) (hi : 1 ≤ χ i) : g i = 0 := by
    have hχ : χ i ≤ 1 := (D.chi_range _).2
    simp [g, le_antisymm hχ hi]
  have hfull : torusFirstTreesActualFastModeCovariance (T := T) D y = Matrix.diagonal g := by
    unfold torusFirstTreesActualFastModeCovariance
    congr 1
    funext i
    let η := (torusFirstStepCharacterModeIndex T).symm i
    change firstIntegrationFastMultiplier D (torusFirstStepActualModeMomentum y η) =
      ((1 - torusFirstStepActualModeCutoff D y η : ℝ) : ℂ) / rgBerezinModeSymbol D.weights y η
    rw [rgBerezinModeSymbol_eq_kasteleyn D.weights y hy hy₁ hy₂ η]
    rfl
  have hm : firstStepConvolutionFastCovariance μ χ =
      Matrix.diagonal (g ∘ firstStepFastModeEmbedding χ) := rfl
  have hk : firstStepConvolutionSlowKernel μ χ =
      torusFirstTreesActualSlowModeKernel (T := T) D y := rfl
  rw [hm,hk,hfull]
  rw [firstStepGaussianConvolutionPartial_mul_slow _ (Matrix.diagonal_transpose _) _ Q]
  exact congrArg (fun z : Algebra k => z * Q) (firstStep_fastConvolution_restrict χ g hg X)

set_option backward.isDefEq.respectTransparency false in
/-- The normalized fast logarithm of the original interaction and sources
reconstructs the actual unnormalized Berezin integral. The Fourier
Jacobian and the free fast normalizations are outside the slow readout.
No inverse of the retained slow quadratic matrix occurs. -/
theorem torusFirstStep_rgBerezin_log_of_absoluteTaylor {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} {d : ℕ} (A : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ A.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) (hT : T ∈ A.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (c ρ : ℝ) (hc : c ≠ 0) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * cut.cutoff.d.1 <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (F : Finset (RGTorusEdgeOrbit T)) (source : RGTorusEdgeOrbit T → ℂ)
    (hsupport : ∀ e ∉ F, source e = 0) (hsource : ∀ e, ‖source e‖ ≤ ρ)
    (hfinite : let base (p : TorusFirstTreesInput T F) :=
        torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          torusFirstTreesInputBaseScalar A β ξ hT cut.cutoff.weights y p
      (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
        (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
          (torusFirstTreesSourceCoefficient i.2 m * ρ^(m.sum (fun _ k => k)) *
            ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base U‖)) /
          ((i.1+1).factorial : ℝ≥0∞)) ≠ ⊤) :
    let k := Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y)
    let rB := c / Real.sqrt cut.cutoff.d.1
    let rW := c * Real.sqrt cut.cutoff.d.1
    let w := cut.cutoff.weights
    let base (p : TorusFirstTreesInput T F) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar A β ξ hT w y p
    let X (p : TorusFirstTreesInput T F) := torusFirstTreesPhysicalSiteInput cut y rB rW out
      (torusFirstTreesInputPattern p) (base p * torusFirstTreesInputSourceFactor source p)
    let C := torusFirstTreesPhysicalSiteCovariance T cut.cutoff y
    let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, X p)
    let W := ∑' j, firstSourceOrdinaryLogCoefficient f j
    let C₀ := (monomialBasis d).coord ∅ W
    let V := W - C₀ • 1
    let S := torusFirstStepSpatialOutputToRetained cut y rB rW out
    let χ := torusFirstStepConvolutionCutoff T cut.cutoff y
    let μ := torusFirstStepConvolutionSymbol T cut.cutoff y
    let Q := bilinearExp k (torusFirstTreesActualSlowModeKernel cut.cutoff y)
    rgBerezin A β hβ ξ hξ T hT w y hy source =
      ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ * firstStepConvolutionNormalization μ χ) *
        berezin k (NormedSpace.exp ((C₀ • 1 + ExteriorAlgebra.map S V) : Algebra k) * Q) ∧
      (monomialBasis d).coord ∅ V = 0 := by
  intro k rB rW w base X C f W C₀ V S χ μ Q
  have hlog := torusFirstStep_actualFastLog_of_absoluteTaylor A β ξ hT cut y c ρ hc hρ out hsep
    F source hsupport hsource hfinite
  obtain ⟨hlog,hscalar⟩ := hlog
  refine ⟨?_,hscalar⟩
  rw [torusFirstStep_singularTwist_iteratedBerezin A β hβ ξ hξ T hT cut.cutoff y hy hy₁ hy₂ source]
  have hrestrict := torusFirstStep_normalizedFast_restrict (T := T) cut.cutoff y hy hy₁ hy₂
    (torusFirstStepConvolutionInsertion A β ξ T hT cut.cutoff y source)
  exact congrArg (fun z : Algebra k =>
    ((torusFirstStepConvolutionFourierJacobian T y)⁻¹ * firstStepConvolutionNormalization μ χ) *
      berezin k z) (hrestrict.trans hlog)

end TiltedIsing.Impl.RG
