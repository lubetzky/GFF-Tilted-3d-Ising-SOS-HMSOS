-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletTorusTail
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSummability
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRootedMass
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Tactic

/-! # Uniform chart budgets for the literal exceptional sampled scalar -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
/-- The empty exterior coordinate of the saturated coefficient uses the
already paid mixed chart estimate at zero exterior scaling. Only the
external generators are scaled. The constant coordinate, including
the signed free-source vertex, is preserved by this map. -/
private theorem sampledUVSaturatedTuple_le_of_chartBudgets
    {Ξ : Type} [TopologicalSpace Ξ] {C : FirstStepFamilyConstants}
    (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.val F.toSmall.bStar)
    (hμ : (sourceFastSetup F z).mu = kasteleynSymbol w)
    (M u : ℝ) (hM : 0 < M) (hu : 0 < u)
    (hfast : ∀ k ∈ physicalMomentumFundamentalSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup F z) k‖ ≤ M)
    (G : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ G.betaRange) (ξ : Ξ) (hξ : ξ ∈ G.parameterRange)
    (cert : RGCoefficientSplitCertificate G β hβ ξ hξ)
    (T : RGTorusShape) (hT : T ∈ G.tori) (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy : ∀ j, ‖y j‖ = 1)
    (chart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (hdet : ∀ P, ((chart P).patchMatrix w y).det ≠ 0)
    (H : ℝ) (hH : 0 ≤ H)
    (hfree : ∀ (e : RGTorusEdgeOrbit T) (a : ℂ),
      hmsosSampledUVOrdinaryActivity (rgTorusPatternSize (torusFirstTreesFreeSourcePattern e))
        1 M C.scale u 0 (rgBerezinEdgeCoefficient T w y e * (Complex.exp a - 1)) ≤
        H * ‖rgBerezinEdgeCoefficient T w y e * (Complex.exp a - 1)‖)
    {S : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ)
    (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S)) :
    let P := sourceFastSetup F z
    let k x v := 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
      (hmsosSampledUVFastValue T y P) x v
    let thin Q := ENNReal.ofReal (hmsosSampledUVOrdinaryActivity
      (rgTorusPatternSize Q) 1 M C.scale u 0 (rgTorusLabelledThinCoefficient G β hβ ξ hξ hT cert w y Q))
    let fat Q := ENNReal.ofReal (hmsosSampledUVFatActivity (chart Q).selected
      1 M C.scale u 0 (rgTorusLabelledFatCoefficient G β hβ ξ hξ hT cert w y Q)
      ((chart Q).patchMatrix w y).det)
    let activity := torusFirstTreesCombinedActivity (F := S) w y A
      (fun Q => ENNReal.ofReal ‖rgTorusPatternSourceMultiplier Q A‖ * (thin Q + fat Q))
      (ENNReal.ofReal H)
    ENNReal.ofReal (‖hmsosSampledUVTupleSource i.2 A‖ *
      ‖hmsosSampledUVTupleCoefficient G β ξ T hT w y P i ∅‖) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport activity k i.2 /
        ((i.1 + 1).factorial : ℝ≥0∞) := by
  intro P k thin fat activity
  let n := torusFirstStepSiteCount T
  let idₙ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := LinearMap.id
  let L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := (0 : ℂ) • idₙ
  let cov := hmsosSampledUVSiteCovariance T y P
  let base v := torusFirstTreesInputBaseScalar G β ξ hT w y (i.2 v)
  let source v := torusFirstTreesInputSourceFactor A (i.2 v)
  let atom v := hmsosSampledUVAtom (i.2 v)
  let X₀ v := ExteriorAlgebra.map (idₙ.prod idₙ) ((base v * source v) • atom v)
  let X v := ExteriorAlgebra.map (idₙ.prod L) ((base v * source v) • atom v)
  let f := (monomialBasis n).coord (∅ : Finset (Fin (2 * n)))
  have hmaps (v : Fin (i.1 + 1)) : ExteriorAlgebra.map (idₙ.prodMap L) (X₀ v) = X v := by
    dsimp only [X₀, X]
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    rfl
  have hscalar : f (gaussianCovarianceJointCumulant cov X) =
      f (gaussianCovarianceJointCumulant cov X₀) := by
    rw [← funext hmaps, torusFirstStep_fastCumulant_naturality_of_external cov L X₀]
    exact grassmannScalarPart_exteriorMap _ _
  have hX : X₀ = fun v => source v • ExteriorAlgebra.map (idₙ.prod idₙ) (base v • atom v) := by
    funext v
    dsimp only [X₀]
    rw [map_smul, map_smul, smul_smul, mul_comm (source v)]
  have hcoef : ‖hmsosSampledUVTupleSource i.2 A‖ *
      ‖hmsosSampledUVTupleCoefficient G β ξ T hT w y P i ∅‖ =
      ‖f (gaussianCovarianceJointCumulant cov X)‖ / ((i.1 + 1).factorial : ℝ) := by
    rw [hscalar, hX, firstTreeCovarianceCumulant_smul_inputs, map_smul, norm_smul]
    unfold hmsosSampledUVTupleCoefficient hmsosSampledUVTupleSource
    simp only [map_smul, norm_smul, norm_inv, Complex.norm_natCast, div_eq_mul_inv]
    change ‖∏ v, source v‖ * (((i.1 + 1).factorial : ℝ)⁻¹ * _) =
      (‖∏ v, source v‖ * _) * (((i.1 + 1).factorial : ℝ)⁻¹)
    ring
  rw [hcoef]
  have hs := sampledUVScaledTuple_le_of_chartBudgets w F z hμ M u hM hu hfast
    G β hβ ξ hξ cert T hT y hy₀ hy chart hdet 0 le_rfl (by simp) (by simp) H hH hfree A i.1 i.2 ∅
  change ENNReal.ofReal (‖f (gaussianCovarianceJointCumulant cov X)‖ / ((i.1 + 1).factorial : ℝ)) ≤ _
    at hs
  exact hs

set_option backward.isDefEq.respectTransparency false in
/-- The physical exceptional torus row on a compact weight region has
absolute mass bounded by a unit-prefactor stretched exponential.
The rate and the unprojected radius are chosen before temperature.
Both the chart cutoff and the absorption of the number of physical
marks enter the lower size threshold. The mixed tuple estimate also
supplies absolute summability of the full centered torus row
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVExceptionalTorus_le_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet) (M a : ℝ) (hM : 0 < M) (ha : 0 < a) :
    ∃ dmax > 0, ∀ (C : FirstStepFamilyConstants) (dmin : ℝ), 0 < dmin →
      ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧
      ∀ᶠ β : ℝ in atTop, let G := F.slice β
      ∀ (hβ : β ∈ G.betaRange) (E : Finset CoefficientRgEdge), ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ G.parameterRange)
        (_cert : RGCoefficientSplitCertificate G β hβ ξ hξ)
        (w : LiquidHoneycombWeights), w ∈ W.weights →
      dmin ≤ C.scale → C.scale ≤ dmax →
      ∀ (T : RGTorusShape) (hT : T ∈ G.tori), N ≤ (T.scale : ℕ) →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → (∀ i, ‖y i‖ = 1) →
      ∀ {ι : Type*} (K : FirstStepFamilyData ι C) (m : ι)
        (fast : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar),
        (∀ x, K.covariance.kernel m x = dressedSourceFastSpatialMatrixElement fast z x) →
        (sourceFastSetup fast z).mu = kasteleynSymbol w →
        (∀ k ∈ physicalMomentumFundamentalSquare,
          ‖movingFastCovarianceSymbol (sourceFastSetup fast z) k‖ ≤ M) →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ ρ / ((E.card : ℝ) + 1) →
      let P := sourceFastSetup fast z
      let val (i : HmsosSampledUVTorusTuple T E) :=
        (hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) -
          hmsosSampledUVTupleSource i.2 0) * hmsosSampledUVTupleCoefficient G β ξ T hT w y P i ∅
      Summable (fun i => ‖val i‖) ∧
      (∑' i : ↥((hmsosSampledUVRegularTorusSet T E a)ᶜ), ENNReal.ofReal ‖val i.val‖) ≤
        ENNReal.ofReal (Real.exp (-c * Real.sqrt (T.scale : ℝ))) := by
  obtain ⟨dmax, u, hdmax, hu, hchart⟩ :=
    hmsosSampledUVChartRoots_of_externalInputs F hparity hexistence W 1 M zero_le_one
  refine ⟨dmax, hdmax, ?_⟩
  intro C dmin hdmin
  obtain ⟨smax, η, hsmax, hη, _, _, hchart⟩ := hchart C
  obtain ⟨H, ρ, _, hρ, hchart⟩ := hchart dmin hdmin
  refine ⟨η * a, ρ, mul_pos hη ha, hρ, ?_⟩
  filter_upwards [hchart] with β hchart
  intro G hβ E
  obtain ⟨N₀, hchart⟩ := hchart hβ
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ((2 * (E.card : ℝ) / (η * a)) ^ 2)
  refine ⟨max N₀ N₁, ?_⟩
  intro ξ hξ cert w hw hdlo hdhi T hT hN y hy₀ hy ι K m fast z hcov hμ hfast A hA P val
  obtain ⟨chart, hdet, hfree, hbudget⟩ := hchart ξ hξ cert w hw 1 0 hdlo hdhi
    zero_le_one le_rfl le_rfl hsmax.le T hT ((le_max_left _ _).trans hN) y hy₀ hy K m fast z hcov
  let S := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let radius := ρ / ((E.card : ℝ) + 1)
  let R := torusFirstStepProjectSources T E (fun _ => (radius : ℂ))
  have hr : 0 ≤ radius := div_nonneg hρ.le (by positivity)
  have hR : ∀ e, ‖R e‖ ≤ ρ := by
    apply hmsosSampledUVProjectSources_norm_le T E ρ hρ.le _
    rw [pi_norm_le_iff_of_nonneg hr]
    exact fun _ => by simp [Complex.norm_real, Real.norm_of_nonneg hr]
  obtain ⟨hsymm, hroot⟩ := hbudget S R hR
  have htuple (i : HmsosSampledUVTorusTuple T E) :=
    sampledUVSaturatedTuple_le_of_chartBudgets w fast z hμ M u hM hu hfast
      G β hβ ξ hξ cert T hT y hy₀ hy chart hdet (H ^ 2) (sq_nonneg H) hfree R i
  have hcut : ((1 : ℝ) * (2 * (E.card : ℝ)) / (η * a)) ^ 2 ≤ (T.scale : ℝ) := by
    simp only [one_mul]
    exact hN₁.trans (by exact_mod_cast (le_max_right N₀ N₁).trans hN)
  have hsymm' := hsymm
  have hroot' := hroot
  simp only [mul_zero] at hsymm' hroot'
  exact ⟨hmsosSampledUVTorusRows_summable_norm_of_saturatedRoots G β ξ hT w y P E radius η 1
    hη.le _ _ hsymm' (by simpa only [ENNReal.ofReal_one] using hroot') htuple A hA,
    hmsosSampledUVExceptionalTorus_le_of_saturatedRoots G β ξ hT w y P E radius η 1 a
      hη zero_le_one ha hcut _ _ hsymm'
      (by simpa only [ENNReal.ofReal_one] using hroot') htuple A hA⟩

end TiltedIsing.Impl.Transfer

end
