-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFixedOutputSum
import TiltedIsing.Impl.RG.CoefficientSplitting

/-! # The fixed-output moving ultraviolet limit from the actual cutoff class -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers
open scoped ENNReal Topology

/-- Fixed-output convergence of the actual moving one-edge coefficient.
It retains the ordered input tuples and the local unitary output gauge.
The positive saturation factor is common to both sides. -/
@[expose] def TorusFirstTreesMovingMarkedFixedOutputAt
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (c ρ : ℝ) : Prop :=
  ∀ (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori),
    Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop →
    ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (E : TorusFirstTreesPlanarSourceEdge)
      (d : ℕ) (site : Fin d → HexCoord) (U : Finset (Fin (2*d))),
      Function.Injective (torusFirstTreesMovingPhysicalOutput site) →
      ∀ root ∈ U.image (torusFirstTreesMovingPhysicalOutput site),
    let planar (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) :=
      (ρ : ℂ) * torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E site U i
    let torus (n : ℕ) (y : TorusFirstTreesMovingTwist)
        (i : FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ)) :=
      (ρ : ℂ) * torusFirstTreesMovingMarkedTorusTerm K.weights y.val
        (movingFastCovarianceSymbol (sourceFastSetup F q)) (K.externalMultiplier q)
        (c / Real.sqrt C.scale) (c * Real.sqrt C.scale) (torusFirstTreesMovingPhysicalOutput site) U
        (fun v => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern v) *
          torusFirstTreesMovingInputActivity A β ξ (hT n) v)
        (rgPlanarEdgeOrbit (T n) E.val) i
    Summable (fun i => ‖planar i‖) ∧
      TendstoUniformly (fun n y => ∑' i, torus n y i) (fun _ => ∑' i, planar i) atTop

/-- The actual moving cutoff estimates supply the fixed-output marked
limit along any admissible diverging torus sequence. One source radius
is chosen before the temperature, slice parameter, and moving member
(the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem torusFirstTrees_movingMarkedFixedOutput_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (hsmall : 2*C.scale < firstIntegrationBoundaryScale K.weights)
    (c : ℝ) (hc : 0 ≤ c)
    (hmargin : c * Real.exp 1 * C.externalMass * Real.sqrt C.scale ≤ freeDimerPressure K.weights / 32) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        β ∈ D.betaRange →
        ∀ ξ ∈ D.parameterRange, ∀ q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar,
          (∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x) →
          (sourceFastSetup F q).mu = kasteleynSymbol K.weights →
          (∀ k, K.externalMultiplier q k =
            firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2*C.scale) k) →
          TorusFirstTreesMovingMarkedFixedOutputAt D β ξ F K q c ρ := by
  obtain ⟨s, η, ρ, hs, hη, hρ, _, hbound⟩ :=
    torusFirstTrees_movingFullFootprintRootedMass_uniform_of_externalInputs family
      hparity hexistence F K hsmall c hc hmargin
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hbound] with β hbound
  intro D hβ ξ hξ q hfast hmu hprofile
  obtain ⟨N, B, hB, hbound⟩ := hbound hβ
  obtain ⟨split⟩ := propFermionInputCoefficientSplitting D β hβ ξ hξ
  intro T hT hscale L M E d site U hsite root hroot
  refine torusFirstTrees_movingMarkedFixedOutputSum_of_reservedMass D T hT hscale β hβ ξ hξ
    F K q hfast hsmall hprofile L M c s η ρ hs hη hρ E site U hsite root hroot B hB ?_
  filter_upwards [tendsto_atTop.mp hscale (N : ℝ)] with n hn
  intro y d' out
  exact (hbound ξ hξ split (T n) (hT n) (by exact_mod_cast hn)
    y.val y.property.1 y.property.2.1 y.property.2.2 q hfast hmu hprofile Finset.univ d' out
    (quotientHex (rgPeriodLattice (T n).basis) root)).1

end TiltedIsing.Impl.RG
