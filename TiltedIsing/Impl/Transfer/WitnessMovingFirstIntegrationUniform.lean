-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegrationFixedWeight
public import TiltedIsing.Impl.RG.FirstStepFamilyData
public import TiltedIsing.Impl.RG.FirstStepFamilyBounds
public import TiltedIsing.Impl.RG.UniformSimpleZeroBounds

/-! # Compact-weight statement for the matched witness first integration -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Statement for the compact-weight form of eq. (5.61) [`eq:witness-insertion-smallness`]
(Proposition 5.46 [`prop:witness-first-integration`]). The normalized liquid weights range in K.
The moving family and exterior cutoff are the data selected by the matched flow
at each weight. The norm parameters and decay constants precede temperature,
torus, weight, matched member, character, labelling, root, and witness size.
The bound is for the unit-weight kernel whose retained-mode image is the
normalized witness coefficient. The norm includes the scalar term and all torus
patterns in the witness envelope, including noncontractible ones. The same
threshold gives absolute summability of the ordinary logarithm and of its BBF
tuples for the ultraviolet comparison (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
def WitnessMovingFirstIntegrationCompactBound {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D) (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily) (cut : K → TorusFirstStepCutoff)
    (c : ℝ) : Prop :=
  ∃ a C rate : ℝ, 0 < a ∧ 0 < C ∧ 0 < rate ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ (w : K) (z : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar)
          (y : Fin 3 → ℂ), IsUnitTwist y →
        ∀ (d : ℕ) (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
          IsUnit (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T (family w) z y)
            (NormedSpace.exp (witnessSpatialInteraction D β ξ hT (cut w) y c out))) ∧
          (∀ U, Summable (fun j => ‖(monomialBasis d).coord U
            (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
              (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T (family w) z y))
              (witnessSpatialInteraction D β ξ hT (cut w) y c out)) j)‖)) ∧
          WitnessMovingOrdinaryTupleSummable D β ξ hT (family w) z (cut w) y c out ∧
          ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
            singleInsertionNorm out a c x
              (witnessMovingUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs
                (family w) z (cut w) y c out) ≤ C * Real.exp (-rate * max (s : ℝ) (D.fatSize β))

/-- The compact estimate supplies the fixed-weight input of the ultraviolet
comparison at the selected cutoff and generator weight. The temperature and
size thresholds can be taken from the compact estimate. -/
theorem WitnessMovingFirstIntegrationCompactBound.fixedWeight
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {marked : RGMarkedEnvelopeBounds D}
    {K : Set NormalizedLiquidWeight} {family : K → DressedDispersionSourceFastFamily}
    {cut : K → TorusFirstStepCutoff} {c : ℝ}
    (h : WitnessMovingFirstIntegrationCompactBound D marked K family cut c) :
    ∃ a > 0, ∀ w : K, WitnessMovingFirstIntegrationBound D marked (family w) (cut w) a c := by
  obtain ⟨a, C, rate, ha, hC, hrate, h⟩ := h
  refine ⟨a, ha, fun w => ⟨C, rate, hC, hrate, ?_⟩⟩
  filter_upwards [h] with β hβ hmem
  obtain ⟨N, hN⟩ := hβ hmem
  exact ⟨N, fun ξ hξ T hT hsize => hN ξ hξ T hT hsize w⟩

/-- The weight-uniform inputs for the exterior charts of the compact estimate.
The pressure input is the conclusion of freeDimerPressure_uniform_lowerBound,
transported to the normalized coordinates. The summability and weighted mass inputs
are the corresponding clauses of firstIntegrationExternalKernel_bounds_uniform at
firstParametersProfile. The common numbers precede the liquid weight. -/
def WitnessMovingCompactExteriorInputs (K : Set NormalizedLiquidWeight) : Prop :=
  ∃ p M b : ℝ, 0 < p ∧ 0 < M ∧ 0 < b ∧
    (∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights) ∧
    (∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt d / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun d j) ≤
        M * d ^ (j : ℕ))

/-- The moving-class hypotheses in the form needed at the compact torus interface.
The common scale is A times s₀. The original operator and analytic family are retained.
Once the witnessed family is supplied, the relevant clauses of the uniform margin
and node theorems are the class covariance, periodic exterior multiplier, plateau,
pressure margin, and boundary and separation caps. -/
def WitnessMovingCompactClassInputs (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily) (cut : K → TorusFirstStepCutoff)
    (A s₀ bStar c : ℝ) : Prop :=
  0 < A ∧ 0 < s₀ ∧ 0 < bStar ∧ ∀ w : K,
    let v := w.val.toLiquidHoneycombWeights
    let F := family w
    (F.toSmall.s₀.1 : ℝ) = s₀ ∧ F.toSmall.bStar = bStar ∧
    (cut w).cutoff.weights = v ∧ (cut w).profile = firstParametersProfile ∧
    (cut w).cutoff.d.1 = A * s₀ ∧
    (∀ z, (sourceFastSetup F z).mu = kasteleynSymbol v) ∧
    ∃ C : FirstStepFamilyConstants,
    ∃ P : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C,
      C.scale = A * s₀ ∧ P.weights = v ∧
      (∀ z x, P.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x) ∧
      (∀ z k, P.externalMultiplier z k =
        firstStepFamilyPeriodicExternal v firstParametersProfile.toFun (2 * C.scale) k) ∧
      (∀ z k, physicalDispersionCutoff (sourceFastSetup F z) k ≠ 0 → P.externalMultiplier z k = 1) ∧
      firstStepFamilyExternalCostConstant C c * Real.sqrt C.scale ≤ freeDimerPressure v / 32 ∧
      C.scale ≤ firstIntegrationBoundaryScale v / 4 ∧
      C.scale ≤ ‖liquidRootPlus v - liquidRootMinus v‖ / 12

end TiltedIsing.Impl.Transfer
end
