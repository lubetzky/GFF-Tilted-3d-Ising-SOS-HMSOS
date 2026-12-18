-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingDefectLimit
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRootedRate
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRootedWindow
import TiltedIsing.Impl.RG.TorusFirstTreesBulkFiniteChartLimit
import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputChart

/-! # Source-rooted bulk derivative defect in finite windows -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge
open scoped ENNReal Topology

/-- Transfer the input-rooted derivative mass to the planar series in a
common chart containing the physical marked edge. Both incidences remain
in the spanning-tree weight for every output (the proof of Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingBulkSourceRootedDefectWindow_le_of_reserve
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x)
    (hsmall : 2*C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2*C.scale) k)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c ρ a s η : ℝ)
    (hρ : 0 < ρ) (ha : 0 ≤ a) (has : 2*a ≤ s) (hη : 0 ≤ η)
    (hfixed : TorusFirstTreesMovingMarkedFixedOutputAt A β ξ F K q c ρ)
    (E : TorusFirstTreesPlanarSourceEdge) (sites : ℕ ≃ HexCoord) (d : ℕ)
    (H : Finset (Fin (2*d))) (V : Finset (Finset (Fin (2*d))))
    (B : ℝ≥0∞) (hB : B ≠ ⊤) :
    let site := firstTreeWindowSite sites d
    let pos := torusFirstTreesMovingPhysicalOutput site
    let y : TorusFirstTreesMovingTwist := ⟨fun _ => 1, by simp⟩
    let base (n : ℕ) (x : TorusFirstTreesInput (T n) Finset.univ) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern x) *
        torusFirstTreesMovingInputActivity A β ξ (hT n) x
    let fast := movingFastCovarianceSymbol (sourceFastSetup F q)
    let slow := K.externalMultiplier q
    let rB := c / Real.sqrt C.scale
    let rW := c * Real.sqrt C.scale
    let edge (n : ℕ) := rgPlanarEdgeOrbit (T n) E.val
    let term (n : ℕ) U := torusFirstTreesMovingMarkedTorusTerm K.weights y.val fast slow rB rW
      pos U (base n) (edge n)
    let planar U := torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E site U
    H.image pos = {E.val.1, E.val.2} →
    (∀ U ∈ V, U.Nonempty) →
    (∀ᶠ n in atTop, ∀ U ∈ V, Summable (term n U)) →
    (∀ᶠ n : ℕ in atTop, ∀ e (out : Fin (2*e) ≃ QuotientHexVertex (rgPeriodLattice (T n).basis)),
      torusFirstTreesMovingSourceRootedDerivativeMass K.weights y.val fast slow rB rW s η
        out (base n) (edge n) ≤ B) →
    (∑ U ∈ V, ENNReal.ofReal (‖(∑' i, planar U i) - planar U ⟨0, fun _ => .inr E⟩‖ *
      Real.exp (a * anchoredTreeLength ((H ∪ U).image (firstTreeWindowOutput sites d))))) ≤ B := by
  intro site pos y base fast slow rB rW edge term planar hH hne hsum hmass
  have hinj : Function.Injective pos := torusFirstTrees_bulkOutput_window_inj sites d
  let family := torusFirstTreesAdmissibleTorusFamily A T hT hscale
  let coeff (n : ℕ) U :=
    ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput (T n) Finset.univ),
      if ∃ j P, i.2 j = Sum.inl P then term n U i else 0
  let limit U := (∑' i, planar U i) - planar U ⟨0, fun _ => .inr E⟩
  have hterm (U : Finset (Fin (2*d))) (hU : U ∈ V) :
      Tendsto (fun n => coeff n U) atTop (𝓝 (limit U)) := by
    obtain ⟨j, hj⟩ := hne U hU
    exact torusFirstTrees_movingInteractionDefect_tendsto_of_fixedOutput A T hT hscale β hβ ξ hξ
      F K q hfast hsmall hprofile L M c ρ hρ hfixed E site U hinj (pos j)
      (Finset.mem_image_of_mem _ hj) y (hsum.mono fun _ hn => hn U hU)
  let weight (U : Finset (Fin (2*d))) := Real.exp (a * anchoredTreeLength ((H ∪ U).image (firstTreeWindowOutput sites d)))
  have hcoef : Tendsto (fun n => ∑ U ∈ V, ENNReal.ofReal (‖coeff n U‖ * weight U)) atTop
      (𝓝 (∑ U ∈ V, ENNReal.ofReal (‖limit U‖ * weight U))) := by
    apply tendsto_finsetSum V
    intro U hU
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hterm U hU).norm.mul_const (weight U))
  apply le_of_tendsto hcoef
  have hchart := torusFirstTrees_bulkOutputChart_eventually A T hT hscale {E} pos hinj
  have hweights := V.eventually_all.mpr fun U _ =>
    torusFirstTrees_bulkOutput_weight_eventually family site (firstTreeWindowOutput sites d)
      (firstTreeWindowOutput_injective sites d) (firstTreeWindowOutput_coordinate sites d) (H ∪ U)
  filter_upwards [hchart, hweights, hmass] with n hchartn hweightsn hmassn
  obtain ⟨_, out, f, hf⟩ := hchartn
  let Γ := rgPeriodLattice (T n).basis
  have h := torusFirstTrees_movingSourceRootedWindowSum_le_of_mass K.weights y.val fast slow rB rW
    s η a ha has hη out f pos hf (base n) (edge n) V B hB (hmassn _ out)
  have hedge : rgTorusEdgeOrbitSupport (edge n) = H.image (quotientHex Γ ∘ pos) := by
    rw [← Finset.image_image, hH, Finset.image_insert, Finset.image_singleton]
    exact torusFirstTrees_projectedEdge_support (T n) E.val E.property.1
  refine le_of_eq_of_le (Finset.sum_congr rfl fun U hU => ?_) h
  have hproj : Function.Injective (quotientHex Γ ∘ pos) :=
    hf ▸ out.injective.comp f.injective
  have hw := hweightsn U hU hproj.injOn
  change torusFirstTreesQuotientTreeLength Γ Prod.fst ((H ∪ U).image (quotientHex Γ ∘ pos)) =
    anchoredTreeLength ((H ∪ U).image (firstTreeWindowOutput sites d)) at hw
  rw [hedge, ← Finset.image_union, hw]

end TiltedIsing.Impl.RG
