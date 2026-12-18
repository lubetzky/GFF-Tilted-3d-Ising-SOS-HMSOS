-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCanonicalPlanarMass

/-! # Positive-degree estimates for one signed planar coefficient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers MeasureTheory
open scoped BigOperators Classical ENNReal

/-- Extract the diameter estimate from the joint diameter and engineering
comparison for the signed planar coefficient. -/
theorem lastMode_movingCanonicalCumulant_diameterWeightedLabelError_of_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (ε r : ℝ) (hε : 0 < ε) (hr : 0 < r)
    (hreserve : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ ε) :
    let Cg := 3 * (Cfast + 1)
    ∀ a cD : ℝ, 0 < a → a ≤ a₀ → 0 ≤ cD →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape}, T ∈ A.tori →
    ∀ {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
      (cert : RGCoefficientSplitCertificate A β hβ ξ hξ),
    ∀ {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
      (p : Fin (m + 1) → FirstTreeCanonicalInput)
      (hi : ∀ i, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset (p i).1 : Set HexVertex)),
      (∀ i, (rgPlanarPatternSize (p i).1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) →
    ∀ (cut : TorusFirstStepCutoff), cut.profile = firstParametersProfile →
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      C₁.scale = cut.cutoff.d.1 →
      (∀ k, D.externalMultiplier a₁ k = firstStepFamilyPeriodicExternal
        cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
      2 * (a + cD) ≤ C₁.rowExponent → 2 * cD ≤ C₁.externalExponent →
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
    ∀ {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)),
      Function.Injective out →
    ∀ (sites : ℕ ≃ HexCoord),
    let coef i := (-1 : ℂ) ^ rgPlanarPatternSize (p i).1 *
      firstTreeCanonicalInputCoefficient cert cut.cutoff.weights y (p i)
    let patch i := (firstTreeCanonicalInputData L M (p i)).2.2
    let P i := torusFirstTrees_projectPlanarPattern T (p i).1 (hi i)
    let ST i := torusFirstStepCanonicalProjectedPatch T L M (p i) (hi i)
    let K i := rgTorusPatchMatrix (ST i)
      (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    (∀ i, coef i ≠ 0 → (K i).det ≠ 0) →
    let Γm := torusFirstStepModePeriodLattice T
    let cB := r / Real.sqrt cut.cutoff.d.1
    let cW := r * Real.sqrt cut.cutoff.d.1
    let W (U : Finset (Fin (2 * d))) := Real.exp (cD *
      Real.sqrt (lastModeOutputDiameter Γm ((fun p => -torusFirstStepModeQuotientEquiv T p) ∘ Prod.fst ∘ out) U))
    let posWeight (U : Finset (Fin (2 * d))) := if 2 ≤ U.card then W U else 0
    let torus := gaussianCovarianceJointCumulant (witnessMovingPhysicalSiteCovariance T F z y)
      (fun i => torusFirstTreesPhysicalSiteInput cut y cB cW out (P i) (coef i))
    let rate := (C₀ * (2 / η ^ 2)) *
      Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    let reserve := 2 * a + η + 2 * cD
    let B₀ := max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
    let support i := (firstTreePatchSupport (patch i)).image (quotientHex Γm)
    let edge := lastMode_movingVacuumSupportEdge D Γm
    ∃ value : Finset (Fin (2 * d)) → ℂ,
    LastModeMovingPlanarLabelCoefficient cert L M p cut y D a₁ r out sites value ∧
    let majorant := ENNReal.ofReal rate *
      (ENNReal.ofReal (∏ v, lastMode_movingVacuumNodeBudget (patch v)
        (coef v) (K v).det c₀ (B₀ + lastMode_ultravioletBoundaryCost C₁ r) (reserve + 2 * ε)) *
        ∑ S : {S : Finset (ForestPair (Fin (m + 1))) // S ∈ wickSpanningTrees},
          ∏ j : Fin m, firstTreeSupportEdge (fun x y => 2 * edge x y)
            (support (firstTreeLabelledParent S j)) (support j.succ))
    ENNReal.ofReal (∑ U, posWeight U * ‖(monomialBasis d).coord U torus - value U‖) ≤ majorant := by
  intro Cg
  have h :=
    lastMode_movingCanonicalCumulant_diameterWeightedError_le_planar_of_fastBounds F hfast D ε r hε hr hreserve
  intro a cD ha haa hcD Ξ _ A T hT β hβ ξ hξ cert m L M p hi hsmall cut hprofile
    y hy₀ hy₁ hy₂ z hbare a₁ hw hf hd hm hExp hExt c₀ η hc₀ hη d out hout sites
    coef patch P ST K hdet Γm cB cW W posWeight torus rate reserve B₀ support edge
  obtain ⟨value, hvalue, herr, _⟩ :=
    h a cD ha haa hcD A hT cert L M p hi hsmall cut hprofile y hy₀ hy₁ hy₂ z hbare
      a₁ hw hf hd hm hExp hExt c₀ η hc₀ hη out hout sites hdet
  exact ⟨value, hvalue, herr⟩

end TiltedIsing.Impl.Transfer
