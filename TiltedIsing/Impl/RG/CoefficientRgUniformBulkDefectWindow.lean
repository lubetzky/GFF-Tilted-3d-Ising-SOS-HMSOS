-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRootedDefectWindow
import TiltedIsing.Impl.RG.CoefficientRgUniformTorusFullFootprint
import TiltedIsing.Impl.RG.CoefficientRgUniformTorusSourceRooted
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingDefectSummability
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingFixedOutputSum
import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputChart
import TiltedIsing.Impl.RG.TorusFirstTreesBulkGlobalOutput

/-! # Source-rooted temperature decay on the planar windows -/

public section

namespace TiltedIsing.Impl.RG

open Classical Filter Lozenge Dimers
open scoped ENNReal Topology

/-- The one-edge planar defect has a common rooted mass bound on every
finite window, with the same temperature rate across compact moving
classes. The two source incidences stay in the spatial weight under
finite-to-planar convergence (Lemma 5.30 [`lem:source-endpoints-localization`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem coefficientRgMovingBulkSourceRootedDefectWindow_uniform_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet)
    {C : FirstStepFamilyConstants} (F : W.weights → DressedDispersionSourceFastFamily)
    (K : ∀ i : W.weights,
      FirstStepFamilyData (DressedSourceParameter (F i).s₀.val (F i).bStar) C)
    (hweight : ∀ i, (K i).weights = i.val)
    (hsmall : ∀ i, 2 * C.scale < firstIntegrationBoundaryScale (K i).weights)
    (P₀ c : ℝ) (hP₀ : 0 < P₀) (hc : 0 ≤ c)
    (hpressure : ∀ w ∈ W.weights, P₀ ≤ freeDimerPressure w)
    (hmargin : c * Real.exp 1 * C.externalMass * Real.sqrt C.scale ≤ P₀ / 32) :
    ∃ a rate M₀ : ℝ, 0 < a ∧ 0 < rate ∧ 0 < M₀ ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
      ∀ hβ : β ∈ D.betaRange,
      ∀ (i : W.weights) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
        (_split : RGCoefficientSplitCertificate D β hβ ξ hξ)
        (q : DressedSourceParameter (F i).s₀.val (F i).bStar),
        (∀ x, (K i).covariance.kernel q x = dressedSourceFastSpatialMatrixElement (F i) q x) →
        (sourceFastSetup (F i) q).mu = kasteleynSymbol (K i).weights →
        (∀ k, (K i).externalMultiplier q k =
          firstStepFamilyPeriodicExternal (K i).weights firstParametersProfile.toFun (2*C.scale) k) →
      ∀ (T : ℕ → RGTorusShape) (_hT : ∀ n, T n ∈ D.tori),
        Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop →
      ∀ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (E : TorusFirstTreesPlanarSourceEdge)
        (sites : ℕ ≃ HexCoord) (d : ℕ) (H : Finset (Fin (2*d))) (V : Finset (Finset (Fin (2*d)))),
        let site := firstTreeWindowSite sites d
        let planar U := torusFirstTreesMovingMarkedPlanarTerm D β ξ (K i) q L M c E site U
        H.image (torusFirstTreesMovingPhysicalOutput site) = {E.val.1, E.val.2} →
        (∀ U ∈ V, U.Nonempty) →
        (∑ U ∈ V, ENNReal.ofReal (‖(∑' i, planar U i) - planar U ⟨0, fun _ => .inr E⟩‖ *
          Real.exp (a * anchoredTreeLength ((H ∪ U).image (firstTreeWindowOutput sites d))))) ≤
          ENNReal.ofReal (M₀ * Real.exp (-rate * Real.rpow β (2/5))) := by
  obtain ⟨s, η, rate, M₀, hs, hη, hrate, hM₀, hOrdinary⟩ :=
    coefficientRgTorusMovingSourceRootedDerivativeRate_uniform_of_externalInputs
      family hparity hexistence W F K hweight hsmall P₀ c hP₀ hc hpressure hmargin
  obtain ⟨s', η', ρ, hs', hη', hρ, _, hFull⟩ :=
    coefficientRgMovingFullFootprintRootedMass_uniform_of_externalInputs
      family hparity hexistence W F K hweight hsmall P₀ c hP₀ hc hpressure hmargin
  let a := s/2
  have ha : 0 < a := half_pos hs
  refine ⟨a, rate, M₀, ha, hrate, hM₀, ?_⟩
  filter_upwards [hOrdinary, hFull] with β hOr hFu
  intro D hβ i ξ hξ split q hfast hmu hprofile T hT hscale L M E sites d H V site planar hH hne
  obtain ⟨N, hN⟩ := hOr hβ
  obtain ⟨N', B', hB', hN'⟩ := hFu hβ
  have hlargeN : ∀ᶠ n : ℕ in atTop, N ≤ (T n).scale :=
    (tendsto_atTop.mp hscale (N : ℝ)).mono fun _ hn => by exact_mod_cast hn
  have hlargeN' : ∀ᶠ n : ℕ in atTop, N' ≤ (T n).scale :=
    (tendsto_atTop.mp hscale (N' : ℝ)).mono fun _ hn => by exact_mod_cast hn
  let base (n : ℕ) (x : TorusFirstTreesInput (T n) Finset.univ) :=
    torusFirstTreesPatchInputSign (torusFirstTreesInputPattern x) *
      torusFirstTreesMovingInputActivity D β ξ (hT n) x
  let fast := movingFastCovarianceSymbol (sourceFastSetup (F i) q)
  let slow := (K i).externalMultiplier q
  let rB := c / Real.sqrt C.scale
  let rW := c * Real.sqrt C.scale
  let pos := torusFirstTreesMovingPhysicalOutput site
  let y : TorusFirstTreesMovingTwist := ⟨fun _ => 1, by simp⟩
  let B := ENNReal.ofReal (M₀ * Real.exp (-rate * Real.rpow β (2/5)))
  have hbound (n : ℕ) (hn : N' ≤ (T n).scale) (tw : TorusFirstTreesMovingTwist) (root' : HexVertex)
      (e : ℕ) (out : Fin (2*e) ≃ QuotientHexVertex (rgPeriodLattice (T n).basis)) :
      torusFirstTreesMovingFullFootprintRootedMass (K i).weights tw.val fast slow rB rW
        s' η' ρ out (base n) (quotientHex (rgPeriodLattice (T n).basis) root') ≤ B' :=
    (hN' i ξ hξ split (T n) (hT n) hn tw.val tw.property.1 tw.property.2.1
      tw.property.2.2 q hfast hmu hprofile Finset.univ e out _).1
  have hfixed : TorusFirstTreesMovingMarkedFixedOutputAt D β ξ (F i) (K i) q c ρ := by
    intro T₁ hT₁ hscale₁ L₁ M₁ E₁ d₁ site₁ U₁ hinj₁ root₁ hroot₁
    refine torusFirstTrees_movingMarkedFixedOutputSum_of_reservedMass D T₁ hT₁ hscale₁
      β hβ ξ hξ (F i) (K i) q hfast (hsmall i) hprofile L₁ M₁ c s' η' ρ hs' hη' hρ E₁ site₁ U₁
      hinj₁ root₁ hroot₁ B' hB' ?_
    filter_upwards [tendsto_atTop.mp hscale₁ (N' : ℝ)] with n hn
    intro tw e out
    exact (hN' i ξ hξ split (T₁ n) (hT₁ n) (by exact_mod_cast hn) tw.val
      tw.property.1 tw.property.2.1 tw.property.2.2 q hfast hmu hprofile Finset.univ e out _).1
  refine torusFirstTrees_movingBulkSourceRootedDefectWindow_le_of_reserve D T hT hscale β hβ ξ hξ
    (F i) (K i) q hfast (hsmall i) hprofile L M c ρ a s η hρ ha.le (by dsimp [a]; linarith) hη.le
    hfixed E sites d H V B ENNReal.ofReal_ne_top hH hne ?_ ?_
  · have hinj : Function.Injective pos := torusFirstTrees_bulkOutput_window_inj sites d
    have hchart := torusFirstTrees_bulkOutputChart_eventually D T hT hscale {E} pos hinj
    filter_upwards [hchart, hlargeN'] with n hchartn hn
    intro U hU
    obtain ⟨_, out, f, hf⟩ := hchartn
    let Γ := rgPeriodLattice (T n).basis
    obtain ⟨j, hj⟩ := hne U hU
    let root := pos j
    have himage : (U.image f).image out = (U.image pos).image (quotientHex Γ) := by
      rw [Finset.image_image, hf, Finset.image_image]
    have hpin : out.symm (quotientHex Γ root) ∈ U.image f := by
      have hr : quotientHex Γ root ∈ (U.image f).image out := by
        rw [himage]
        exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hj)
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hr
      rwa [← he, out.symm_apply_apply]
    exact (torusFirstTrees_movingWindowMarkedNorm_summable_of_reservedMass (K i).weights y.val
      fast slow rB rW s' η' ρ hs'.le hη'.le hρ out f pos hf (base n)
      (quotientHex Γ root) (rgPlanarEdgeOrbit (T n) E.val) U hpin
      (ne_top_of_le_ne_top hB' (hbound n hn y root _ out))).of_norm
  · filter_upwards [hlargeN] with n hn
    intro e out
    exact hN i ξ hξ split (T n) (hT n) hn y.val y.property.1 y.property.2.1
      y.property.2.2 q hfast hmu hprofile Finset.univ e out _

end TiltedIsing.Impl.RG
