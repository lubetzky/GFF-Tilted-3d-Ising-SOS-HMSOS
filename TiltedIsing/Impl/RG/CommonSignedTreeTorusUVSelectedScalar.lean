-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVScalarTaylor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeBudgets
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuumReserve
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRootedMass
import Mathlib.Tactic

/-! # The signed repeated-source scalar series on the common physical chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Topology NNReal

/-- On the common chart the rooted sums at the two native cutoffs
 control the repeated-source scalar of the independently specified shell.
 The connected-order difference uses the same bare patch-site insertion
 at both cutoffs. The projected planar edge amplitude has radius
 `R / (E.card + 1)`, fixed before the grid on each support. §5.4.2 [`sec:critical-flow`]; Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusNativeRepeatedVacuum_of_commonChart
    {Ξ : Type} [TopologicalSpace Ξ] (family : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet)
    (Bcap P₀ : ℝ) (hBcap : 0 < Bcap) (hP₀ : 0 < P₀)
    (hpressure : ∀ w ∈ W.weights, P₀ ≤ freeDimerPressure w) :
    ∃ cap > 0, ∀ (C : FirstStepFamilyConstants) (s : {x : ℝ // 0 < x}), s.val ≤ cap →
    ∃ R q B Ksrc : ℝ, 0 < R ∧ 0 < q ∧ 0 < B ∧ 0 < Ksrc ∧
      ∀ᶠ β : ℝ in atTop, let D := family.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
        ∀ (w : LiquidHoneycombWeights) (hw : w ∈ W.weights)
          (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
          (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
          (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
        ∀ (G : CoefficientRgSampledPhysicalGrid T), G.twist 0 = 1 →
          ‖G.twist 1‖ = 1 → ‖G.twist 2‖ = 1 →
        ∀ (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
          (K : FirstStepFamilyData (DressedSourceParameter S.family.s₀.val S.family.bStar) C),
          K.weights = w →
          S.family.source.chart = kasteleynFamilyChart w →
          firstStepFamilyMovingSupportConstant S.family.source ≤ Bcap →
          S.family.s₀ = s → S2PhysicalChart S.family S.member O →
          (∀ x, K.covariance.kernel S.member x =
            dressedSourceFastSpatialMatrixElement S.family S.member x) →
          (sourceFastSetup S.family S.member).mu = kasteleynSymbol w →
          2 * C.scale < firstIntegrationBoundaryScale w →
          (∀ k, K.externalMultiplier S.member k =
            firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2*C.scale) k) →
        ∀ (cut : TorusFirstStepCutoff) (d : ℝ) (hd : 0 < d)
          (ha : d ≤ liquidRootAngle₁ w / 4),
          cut.cutoff = firstParametersCutoff w d hd ha →
          firstStepFamilyMovingSupportConstant S.family.source * s.val ≤ d →
          d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi →
          6*d < ‖liquidRootPlus w - liquidRootMinus w‖ →
        ∀ (r : ℝ), r ≠ 0 → ∀ (v : JetFlowLocalVector) (E : Finset CoefficientRgEdge) (e : E),
          let Z := physicalTorusCompensatedUVPolynomial D β ξ hT G S O cut r G.sites E
          let a := grassmannScalarPart G.modes
          let ratio A := a (physicalTorusFirstShellMoment G (movingNativeChart O) v (Z A)) / a (Z A)
          let c j k (A : CoefficientRgFiniteSource E) :=
            physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites A j k
          let cost := B * Real.exp (-q * Real.rpow β (2/5)) *
            Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) + Ksrc * R * E.card
          let row k (A : CoefficientRgFiniteSource E) := c 1 k A - c 0 k A
          let e₂ : Fin 2 → E := fun _ => e
          (∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R / (E.card + 1) → ∀ j : Fin 2,
            Summable (fun k => ‖c j k X‖) ∧ (∑' k, ‖c j k X‖) ≤ cost) ∧
            Summable (fun k => ‖coefficientRgSourceTaylorReadout (row k) e₂‖) ∧
              coefficientRgSourceTaylorReadout (fun A => Complex.log (ratio A / ratio 0)) e₂ =
                ∑' k, coefficientRgSourceTaylorReadout (row k) e₂ := by
  obtain ⟨cap₁,hcap₁,I,E₀,hI,hE₀,hbudget⟩ :=
    physicalTorusUVNativeBudgets_of_supportBound Bcap hBcap
  obtain ⟨cap₂,hcap₂,hfac⟩ := physicalTorusUVJetFactors_of_supportBound Bcap hBcap
  refine ⟨min cap₁ cap₂,lt_min hcap₁ hcap₂,?_⟩
  intro C s hs
  obtain ⟨M,G₀,hM,hG₀,hbud⟩ := hbudget C s (hs.trans (min_le_left _ _))
  obtain ⟨R,q,B,Ksrc,hR,hq,hB,hKsrc,hsite⟩ :=
    physicalTorusUVBareSiteConnected_uniform_of_nativeBudgets family hexistence hparity W C
      P₀ M G₀ hP₀ hM hG₀ hpressure
  refine ⟨R,q,B,Ksrc,hR,hq,hB,hKsrc,?_⟩
  filter_upwards [hsite] with β hsite
  intro D hβ
  obtain ⟨N,hsite⟩ := hsite hβ
  refine ⟨N,?_⟩
  intro w hw ξ hξ split T hT hN G hy₀ hy₁ hy₂ S O K hK hchart hsup hscale hO
    hfast hmu hsmall hprofile cut d hd ha hcut hmov hins hsep r hr v E e
  have hj j := hfac G S w O hchart hsup (by rw [hscale]; exact hs.trans (min_le_right _ _)) hO j
  let mf j := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
  have hc (j : Fin 2) : physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j =
      torusFirstTreesMovingSiteCovariance T G.twist (mf j) := by
    ext b white
    rw [physicalTorusUVEffectiveSiteCovariance_eq_nativeFourier G S O w d hd ha hchart
      (by rwa [hscale]) hO hins cut hcut hsep r hr j b white]
    simp only [mf, torusFirstTreesMovingSiteCovariance, torusFirstStepMovingPeriodicRow,
      Matrix.of_apply, Function.comp_apply, map_sub, mul_assoc]
  let radius : ℝ≥0 := ⟨R / (E.card + 1), by positivity⟩
  have hrad : 0 < radius := div_pos hR (by positivity)
  let B₀ := B * Real.exp (-q * Real.rpow β (2/5)) *
    Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) + Ksrc * R * E.card
  have hmass (X : CoefficientRgFiniteSource E) (hX : ‖X‖ ≤ (radius : ℝ)) (j : Fin 2) :
      Summable (fun k => ‖physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X j k‖) ∧
        (∑' k, ‖physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X j k‖) ≤ B₀ := by
    obtain ⟨hi,h2,hD,hJ,hbud⟩ := hbud w S.family S.member O K hchart hsup hscale hO hfast
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let a := torusFirstStepProjectSources T E X
    obtain ⟨hm, hrow⟩ := hbud j
    have hwcut : cut.cutoff.weights = w := by rw [hcut]; rfl
    have hA (q : RGTorusEdgeOrbit T) : ‖a q‖ ≤ R :=
      hmsosSampledUVProjectSources_norm_le T E R hR.le X hX q
    have hlog := hsite w hw ξ hξ split T hT hN G.twist hy₀ hy₁ hy₂ S.family K S.member O I E₀
      hK hfast hmu hsmall hprofile hO hI hE₀.le hi h2 hD hJ j hm (hrow T G.twist)
      cut hwcut G.sitePairs G.sites J a R hR.le le_rfl hA
    have hrowEq (k : ℕ) : physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X j k =
        firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
          (gaussianCovarianceFunctional (torusFirstTreesMovingSiteCovariance T G.twist (mf j)))
          (physicalTorusUVBareSiteInsertion D β ξ hT cut G.twist J a)) k := by
      unfold physicalTorusUVSiteLogOrder
      rw [hc j]
    change Summable (fun k => ‖physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X j k‖) ∧
      (∑' k, ‖physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X j k‖) ≤ B₀
    simp_rw [hrowEq]
    refine ⟨hlog.1, hlog.2.trans ?_⟩
    dsimp only [B₀]
    apply add_le_add le_rfl
    have hcard : J.card ≤ E.card := Finset.card_image_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
  dsimp only
  refine ⟨hmass, ?_⟩
  apply physicalTorusNativeVacuum_repeated_eq_siteOrders_of_circleMass D β ξ hT G S O cut r G.sites
    v e hj mf hc hrad B₀
  intro t ht j
  apply hmass _ _ j
  rw [norm_smul, Pi.norm_single, norm_one, mul_one]
  exact ht

end TiltedIsing.Impl.RG.Packet3

