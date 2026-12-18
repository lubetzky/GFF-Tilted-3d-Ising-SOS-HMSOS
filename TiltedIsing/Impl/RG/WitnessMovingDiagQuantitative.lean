-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarSelected
public import TiltedIsing.Impl.Transfer.WitnessMovingQuantitativeCutoff
public import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
public import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegrationCompact
public import TiltedIsing.Impl.RG.FirstStepFamilyMovingData
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
public import TiltedIsing.Impl.Transfer.LastModeSourceFormula
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompactRoot
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarChart
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletScalar
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedRows
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteRadius
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarCollision
public import TiltedIsing.Impl.Transfer.WitnessFirstStepCompactPressure
public import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastUniform
public import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastJets
public import TiltedIsing.Impl.Transfer.WitnessMovingCompactCutoffJets
public import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformPlanarExterior
public import TiltedIsing.Impl.Transfer.WitnessMovingQuantitativeFirstIntegration
public import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.RG.FirstIntegrationExternalNode
public import TiltedIsing.Impl.RG.WitnessMovingDiagFirstIntegration
public import TiltedIsing.Impl.RG.WitnessMovingDiagCompactRoot
public import TiltedIsing.Impl.RG.WitnessMovingDiagCollision
import Mathlib.Tactic

/-! # The compact moving first integration at the quantitative cutoff, and the ultraviolet vacuum with size decay, on the diagonal slices (ports of `...QuantitativeFirstIntegration` and `lastMode_movingUltravioletVacuum_withSizeDecay_of_quantitativeCutoff`) -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach
open RG Dimers Lozenge
open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal ContDiff Topology FirstSourceGaussianBanach

noncomputable section

/-- The compact moving witness norm estimate at the quantitative selector.
The Kasteleyn chart and outer-scale floor control the physical fast kernel.
The exterior mass and pressure margin come from the uniform bare estimates.
The radius also makes the exterior multiplier one on the moving support
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]; Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessMovingFirstIntegrationQuantitative_of_compactChart_diag
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (hHpos : 0 < F.shapeConstant) (m : CoefficientRgMarkedEnvelopeFamily F)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
    ∃ ε > 0, ∀ (family : K → DressedDispersionSourceFastFamily) (s d : ℝ)
      (_hs : 0 < s) (hd : 0 < d), d ≤ ε →
      (∀ w, (family w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
      (∀ w, s ≤ (family w).s₀.1) →
      (∀ w, firstStepFamilyMovingSupportConstant (family w).source * (family w).s₀.1 ≤ d) →
      ∃ cut : K → TorusFirstStepCutoff,
        (∀ w β (ξ : (ℝ × ℝ)) T y,
          witnessFirstStepQuantitativeCutoffFamily c d hc hd β ξ T
            w.val.toLiquidHoneycombWeights y = cut w) ∧
        (∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
          (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.1 = d ∧
          ∀ z k, physicalDispersionCutoff (sourceFastSetup (family w) z) k ≠ 0 →
            firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
              (2 * (cut w).cutoff.d.1) k = 1) ∧
        WitnessMovingFirstIntegrationCompactBoundDiag F m K family cut c := by
  obtain ⟨δ, hδ, hδcut⟩ :=
    witnessFirstStepQuantitativeCutoffFamily_eq_capped_of_smallRadius K hK c hc
  obtain ⟨g, hg, hgeom⟩ := witnessFirstStep_sourceCutoffRadius_lower_uniform K hK
  obtain ⟨p, hp, hpress⟩ := witnessFirstStep_freeDimerPressure_lower_uniform K hK
  obtain ⟨M, b, hM, hb, hext⟩ := witnessFirstStep_planarExterior_uniform
    firstParametersProfile.gevrey firstParametersProfile.support
  let L := c * Real.exp 1 * (3 * Real.exp 1 * M)
  have hL : 0 < L := by dsimp [L]; positivity
  let r := (p / (32 * L)) ^ 2
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨min δ (min g r), lt_min hδ (lt_min hg hr), ?_⟩
  intro family s d hs hd hsmall hchart hscale hsupport
  have hdδ := hsmall.trans (min_le_left δ (min g r))
  have hdg := (hsmall.trans (min_le_right _ _)).trans (min_le_left g r)
  have hdr := (hsmall.trans (min_le_right _ _)).trans (min_le_right g r)
  let cut (w : K) := witnessFirstStepCappedCutoff w.val.toLiquidHoneycombWeights d hd
  have hcut (w : K) : (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.1 = d := by
    obtain ⟨hw, hp, hr⟩ := witnessFirstStepCappedCutoff_spec w.val.toLiquidHoneycombWeights d hd
    exact ⟨hw, hp, hr.trans (min_eq_right (hdg.trans (hgeom w.val w.property)))⟩
  have hsel (w : K) {X : Type} (β : ℝ) (ξ : X) (T : RGTorusShape) (y : Fin 3 → ℂ) :
      witnessFirstStepQuantitativeCutoffFamily c d hc hd β ξ T w.val.toLiquidHoneycombWeights y =
        cut w := (hδcut w d hd hdδ β ξ T y).1
  have hmargin : L * Real.sqrt d ≤ p / 32 := by
    have hq : 0 ≤ p / (32 * L) := by positivity
    have h := mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hdr).trans_eq (Real.sqrt_sq hq)) hL.le
    have he : L * (p / (32 * L)) = p / 32 := by field_simp
    exact h.trans_eq he
  refine ⟨cut, fun w β ξ T y => hsel w β ξ T y, ?_, ?_⟩
  · intro w
    exact ⟨(hcut w).1, (hcut w).2.1, (hcut w).2.2,
      fun z k hk => witnessMoving_cutoffPlateau_of_supportScale _ _ _
      (hchart w) (hcut w).1 (hcut w).2.1 (by
        have hdg' := hdg.trans (hgeom w.val w.property)
        have ha : d ≤ liquidRootAngle₁ w.val.toLiquidHoneycombWeights / 8 :=
          hdg'.trans ((min_le_left _ _).trans (min_le_left _ _))
        have hdist := norm_fst_le (liquidRootPlus w.val.toLiquidHoneycombWeights -
          liquidRootMinus w.val.toLiquidHoneycombWeights)
        rw [show (liquidRootPlus w.val.toLiquidHoneycombWeights -
          liquidRootMinus w.val.toLiquidHoneycombWeights).1 =
            2 * liquidRootAngle₁ w.val.toLiquidHoneycombWeights by
          simp [liquidRootPlus, liquidRootMinus]; ring,
          Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num) (liquidRootAngles_mem_Ioo _).1.1)] at hdist
        rw [(hcut w).2.2]
        linarith) ((hsupport w).trans_eq (hcut w).2.2.symm) z k hk⟩
  · have hbare (w : K)
        (z : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar) :
        (sourceFastSetup (family w) z).mu = kasteleynSymbol w.val.toLiquidHoneycombWeights := by
      funext k
      change (family w).source.chart.D.μ (physicalPlaneToComplex k) = _
      simpa only [hchart w, kasteleynFamilyChart] using
        kasteleynBareDispersion_plane w.val.toLiquidHoneycombWeights k
    refine witnessMovingFirstIntegrationCompact_of_uniformKernels_diag F hHpos m hexistence hparity
      K family cut d c hd hc hcut hbare p M b hp hM hb hpress
      (fun w _ => hext w.toLiquidHoneycombWeights) hmargin ?_
    refine witnessMovingFastWeightedMass_uniform K hK family s 3 1 hs (by norm_num)
      one_pos hscale hchart ?_
    intro w n k
    have hfac : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
    exact (lastMode_kasteleynSymbol_iteratedFDeriv_le_three _ n k).trans (by
      simp only [one_pow, mul_one]
      nlinarith)

set_option backward.isDefEq.respectTransparency false in
/-- The selected cutoff supplies the compact planar vacuum, the colliding
lift estimate and the physical ultraviolet scalar on the very same moving
family. The planar density is chosen before the torus and twist, and the
ordinary first integration supplies the summability of the physical logarithm.
The finite scalar error retains the reciprocal square-root size bound.
The scalar estimate uses any planar data with the same weights and fast kernel
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingUltravioletVacuum_withSizeDecay_of_quantitativeCutoff_diag
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (hHpos : 0 < F.shapeConstant) (m : CoefficientRgMarkedEnvelopeFamily F)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
    ∃ dmax > 0, ∀ (family : K → DressedDispersionSourceFastFamily) (s d : ℝ)
        (_hs : 0 < s) (hd : 0 < d), d ≤ dmax →
      (∀ w, (family w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
      (∀ w, s ≤ (family w).s₀.1) →
      (∀ w, firstStepFamilyMovingSupportConstant (family w).source * (family w).s₀.1 ≤ d) →
      ∃ cut : K → TorusFirstStepCutoff,
        (∀ w β (ξ : (ℝ × ℝ)) T y,
          witnessFirstStepQuantitativeCutoffFamily c d hc hd β ξ T
            w.val.toLiquidHoneycombWeights y = cut w) ∧
        (∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
          (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.1 = d ∧
          ∀ z k, physicalDispersionCutoff (sourceFastSetup (family w) z) k ≠ 0 →
            firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
              (2 * (cut w).cutoff.d.1) k = 1) ∧
        WitnessMovingFirstIntegrationCompactBoundDiag F m K family cut c ∧
      ∃ C : FirstStepFamilyConstants,
      ∃ D : (w : K) → FirstStepFamilyData
        (DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar) C,
        C.scale = d ∧
        (∀ w, (D w).weights = w.val.toLiquidHoneycombWeights ∧
          (∀ z x, (D w).covariance.kernel z x =
            dressedSourceFastSpatialMatrixElement (family w) z x) ∧
          (∀ z k, (D w).externalMultiplier z k =
            firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
              (2 * (cut w).cutoff.d.1) k)) ∧
          (∃ B rate η : ℝ,
            0 < B ∧ 0 < rate ∧ 0 < η ∧ ∀ᶠ β : ℝ in atTop,
              ∀ hβ : β ∈ (F.slice β).betaRange, ∀ ξ (hξ : ξ ∈ (F.slice β).parameterRange),
                ∀ (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ) w (member : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar) (x : HexCoord)
                  (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
                  let term := lastMode_movingPlanarVacuumRootTerm Q L M (D w) member x
                  Summable (fun i => ‖term i‖) ∧
                    ‖∑' i, term i‖ ≤ B * Real.exp (-rate * Real.rpow β (2 / 5)) ∧
                    ∀ H : ℝ, (∑' i, if H ≤ ∑ j, (2 * (rgPlanarPatternSize (i.2 j).1 : ℝ)) then
                      ENNReal.ofReal ‖term i‖ else 0) ≤
                        ENNReal.ofReal (Real.exp (-η * H) * (B * Real.exp (-rate * Real.rpow β (2 / 5))))) ∧
          (∃ B rate a : ℝ,
            0 < B ∧ 0 < rate ∧ 0 < a ∧ ∀ᶠ β : ℝ in atTop,
              ∀ hβ : β ∈ (F.slice β).betaRange, ∀ ξ (hξ : ξ ∈ (F.slice β).parameterRange),
                ∀ (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ) w
                  (member : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar)
                  (T : RGTorusShape) (hT : T ∈ (F.slice β).tori) (y : Fin 3 → ℂ),
                y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                ∀ (x : HexCoord) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
                  let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
                  let bad (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
                    x ∈ witnessFirstStepPlanarVacuumCells i ∧
                      ¬ Set.InjOn q (witnessFirstStepPlanarVacuumCells i : Set HexCoord)
                  (∑' i : {i // bad i},
                    ENNReal.ofReal ‖lastMode_movingPlanarVacuumRootTerm Q L M (D w) member x i.val‖) ≤
                      ENNReal.ofReal (B * Real.exp (-rate * Real.rpow β (2 / 5)) *
                        Real.exp (-a * Real.sqrt (T.scale : ℝ)))) ∧
          ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange, ∃ N : ℕ,
              ∀ ξ (hξ : ξ ∈ (F.slice β).parameterRange) (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
                w (member : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar),
              let DW := D w
              ∀ {ι : Type*} {C' : FirstStepFamilyConstants} (planar : FirstStepFamilyData ι C')
                (planarMember : ι) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
              planar.weights = DW.weights →
              (∀ u, planar.covariance.kernel planarMember u = DW.covariance.kernel member u) →
              let Δ := ∑' i, lastMode_movingPlanarVacuumRootTerm Q L M planar planarMember 0 i
              let δ := Real.exp (-b * Real.rpow β (2 / 5))
              ‖Δ‖ ≤ B * δ ∧
              ∀ (T : RGTorusShape) (hT : T ∈ (F.slice β).tori), N ≤ T.scale →
              ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
              ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
                (∀ u, DW.covariance.kernel member u =
                  dressedSourceFastSpatialMatrixElement S.family S.member u) →
              ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (r : ℝ),
              let log := S.ultravioletSiteLog β ξ hT (cut w) r out
              (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) ∧
                WitnessMovingOrdinaryTupleSummable (F.slice β) β ξ hT S.family S.member (cut w) y r out ∧
                ‖grassmannScalarPart d (∑' j, log j) - (rgTorusVolume T : ℂ) * Δ‖ ≤ B * δ / (1 + Real.sqrt (T.scale : ℝ)) := by
  obtain ⟨ε, hε, hselect⟩ := witnessMovingFirstIntegrationQuantitative_of_compactChart_diag F hHpos m hexistence hparity K hK c hc
  obtain ⟨p, hp, hpressure⟩ := witnessFirstStep_freeDimerPressure_lower_uniform K hK
  obtain ⟨Mext, bExt, hMext, hbExt, hext⟩ := witnessFirstStep_planarExterior_uniform
    firstParametersProfile.gevrey firstParametersProfile.support
  let cost := c * Real.exp 1 * (3 * Real.exp 1 * Mext)
  have hcost : 0 < cost := by dsimp only [cost]; positivity
  let r := (p / (32 * cost)) ^ 2
  have hr : 0 < r := by dsimp only [r]; positivity
  refine ⟨min ε (min (1 / 2) r), lt_min hε (lt_min (by norm_num) hr), ?_⟩
  intro family s d hs hd hsmall hchart hscale hsupport
  have hdhalf := (hsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hdr := (hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hmargin : cost * Real.sqrt d ≤ p / 32 := by
    have hq : 0 ≤ p / (32 * cost) := by positivity
    have hh := mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hdr).trans_eq (Real.sqrt_sq hq)) hcost.le
    have he : cost * (p / (32 * cost)) = p / 32 := by field_simp
    exact hh.trans_eq he
  obtain ⟨cut, hcut, hgeometry, hfirst⟩ :=
    hselect family s d hs hd (hsmall.trans (min_le_left _ _)) hchart hscale hsupport
  obtain ⟨C, D, hC, hD, Cfast, a₀, M₀, hCfast, ha₀, hM₀, hfast, hmass⟩ :=
    lastMode_compactPlanarFirstStepData_of_selectedCutoff
      K hK family s d hs hd hscale hchart cut hgeometry hdhalf
  have hthin := lastMode_movingPlanarVacuum_uniform_of_compact_and_externalInputs_diag F hexistence hparity K hK D (fun w => (hD w).1)
  refine ⟨cut, hcut, hgeometry, hfirst, C, D, hC, hD, hthin, ?_, ?_⟩
  · obtain ⟨B, rate, a, hB, hrate, ha, hcollision⟩ :=
      lastMode_movingPlanarVacuum_collidingMass_uniform_of_pressureFloor_diag F hHpos hexistence hparity p hp C
    refine ⟨B, rate, a, hB, hrate, ha, ?_⟩
    filter_upwards [hcollision] with β hcollision
    intro hβ ξ hξ Q w member T hT y hy₀ hy₁ hy₂ x L M
    apply hcollision hβ ξ hξ Q (family w) (D w) ?_ L M T hT (cut w) ?_
      y hy₀ hy₁ hy₂ member member ((hD w).2.1 member) x
    · rw [(hD w).1]
      exact hpressure w w.property
    · exact (hgeometry w).1.trans (hD w).1.symm
  · obtain ⟨L, matching, B, b, a, hB, hb, ha, hroot⟩ :=
      lastMode_movingVacuum_rootDifference_uniform_of_compactCharts_diag F hHpos hexistence hparity
        K family cut d c hd hc.le (fun w => ⟨(hgeometry w).1, (hgeometry w).2.1, (hgeometry w).2.2.1⟩)
        p Mext bExt hp hMext hbExt hpressure (fun w _ => hext w.toLiquidHoneycombWeights) hmargin
        Cfast a₀ M₀ hCfast ha₀ hM₀ hfast hmass D (fun w => (hD w).1)
    obtain ⟨B', b', _, hB', hb', _, hbulk⟩ := hthin
    obtain ⟨_, _, _, _, _, _, hfirst⟩ := hfirst
    let a' := a / 2
    have ha' : 0 < a' := half_pos ha
    let V := 12 * F.shapeConstant ^ 2 / a' ^ 4
    let Ksize := 1 + 1 / a'
    have hV : 0 ≤ V := by dsimp only [V]; positivity
    have hKsize : 0 ≤ Ksize := by dsimp only [Ksize]; positivity
    refine ⟨B' + V * B * Ksize, min b b', by positivity, lt_min hb hb', ?_⟩
    filter_upwards [hroot, hbulk, hfirst, eventually_ge_atTop (0 : ℝ)] with β hroot hbulk hfirst hβ₀
    intro hβ
    obtain ⟨Nroot, hroot⟩ := hroot hβ
    obtain ⟨Nfirst, hfirst⟩ := hfirst hβ
    refine ⟨max Nroot Nfirst, ?_⟩
    intro ξ hξ Q w member DW ι C' planar planarMember L' M' hweights hkernel Δ δ
    have hΔeq : (∑' i, lastMode_movingPlanarVacuumRootTerm Q L (matching DW.weights) DW member 0 i) = Δ := by
      refine tsum_congr fun i => ?_
      exact (lastMode_movingPlanarVacuumRootTerm_eq_of_fastKernel Q L (matching DW.weights)
        DW member planar planarMember hweights.symm (fun u => (hkernel u).symm) 0 i).trans
        (lastMode_movingPlanarVacuumRootTerm_eq_of_patchChoice Q L L' (matching DW.weights) M'
          planar planarMember 0 i)
    rw [← hΔeq]
    have hβpos : 0 ≤ Real.rpow β (2 / 5) := Real.rpow_nonneg hβ₀ _
    have hdecay {r : ℝ} (hr : min b b' ≤ r) : Real.exp (-r * Real.rpow β (2 / 5)) ≤ δ :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) hβpos)
    have hΔ := (hbulk hβ ξ hξ Q w member 0 L (matching DW.weights)).2.1
    refine ⟨hΔ.trans ((mul_le_mul_of_nonneg_left (hdecay (min_le_right _ _)) hB'.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hV hB.le) hKsize)) (Real.exp_pos _).le)), ?_⟩
    intro T hT hN y hy S hS hmember degree out r log
    have hbareAux (Fst : DressedDispersionSourceFastFamily)
        (u : DressedSourceParameter Fst.toSmall.s₀.1 Fst.toSmall.bStar) (he : Fst = family w) :
        (sourceFastSetup Fst u).mu = kasteleynSymbol (cut w).cutoff.weights := by
      subst Fst
      rw [(hgeometry w).1]
      funext k
      change (family w).source.chart.D.μ (physicalPlaneToComplex k) = _
      simpa only [hchart w, kasteleynFamilyChart] using
        kasteleynBareDispersion_plane w.val.toLiquidHoneycombWeights k
    have hfAux (Fst : DressedDispersionSourceFastFamily)
        (u : DressedSourceParameter Fst.toSmall.s₀.1 Fst.toSmall.bStar) (he : Fst = family w) :
        let moment := firstSourceExternalMomentSeries
          (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T Fst u y))
          (witnessSpatialInteraction (F.slice β) β ξ hT (cut w) y c out)
        (∀ U, Summable (fun j => ‖(monomialBasis degree).coord U
          (firstSourceOrdinaryLogCoefficient moment j)‖)) ∧
          WitnessMovingOrdinaryTupleSummable (F.slice β) β ξ hT Fst u (cut w) y c out := by
      subst Fst
      obtain ⟨_, hlog, htuple, _⟩ :=
        hfirst ξ hξ T hT ((le_max_right _ _).trans hN) w u y hy degree out
      exact ⟨hlog, htuple⟩
    obtain ⟨hlog, htuple⟩ := hfAux S.family S.member hS
    obtain ⟨hlog', htuple'⟩ :=
      S.ultravioletSeries_summable_of_radius β ξ hT (cut w) r c hc.ne' out hlog htuple
    refine ⟨hlog', htuple', ?_⟩
    let scalar := (grassmannScalarPart degree).toContinuousLinearMap
    have hterm (j : ℕ) : scalar (log j) = scalar (S.ultravioletSiteLog β ξ hT (cut w) c out j) := by
      change (monomialBasis degree).coord ∅ (S.ultravioletSiteLog β ξ hT (cut w) r out j) =
        (monomialBasis degree).coord ∅ (S.ultravioletSiteLog β ξ hT (cut w) c out j)
      rw [S.ultravioletSiteLog_coordinate_changeRadius β ξ hT (cut w) r c hc.ne' out j ∅]
      simp
    have hlogC : ∀ U, Summable (fun j => ‖(monomialBasis degree).coord U
        (S.ultravioletSiteLog β ξ hT (cut w) c out j)‖) := hlog
    have heq : scalar (∑' j, log j) =
        scalar (∑' j, S.ultravioletSiteLog β ξ hT (cut w) c out j) := by
      rw [scalar.map_tsum (firstSourceExternal_norm_summable_of_coordinates _ hlog').of_norm,
        scalar.map_tsum (firstSourceExternal_norm_summable_of_coordinates _ hlogC).of_norm]
      exact tsum_congr hterm
    change ‖scalar (∑' j, log j) - _‖ ≤ _
    rw [heq]
    let u := Real.sqrt (T.scale : ℝ)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    let finiteMass := (B * Real.exp (-b * Real.rpow β (2 / 5))) * Real.exp (-a' * u)
    have hscalar := S.ultravioletScalar_le_of_rootDifference hT (cut w) c out Q L
      (matching DW.weights) DW ((hgeometry w).1.trans (hD w).1.symm) member
      a' finiteMass ha' (by dsimp only [finiteMass]; positivity) hlog htuple (fun x => by
        have hx := hroot ξ hξ Q T hT ((le_max_left _ _).trans hN) w y
          hy.1 hy.2.1 hy.2.2 S hS (hbareAux S.family S.member hS) member hmember x out
        have hexp : Real.exp (-a * u) = Real.exp (-a' * u) * Real.exp (-a' * u) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [a']
          ring
        simpa only [finiteMass, u, hexp, mul_assoc] using hx)
    replace hscalar := hscalar.trans (show 12 * (F.slice β).shapeConstant ^ 2 / a' ^ 4 * finiteMass ≤
        V * finiteMass from mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (F.slice β).shapeConstant_pos.le
            (F.shapeConstant_bound β hβ) 2) (by norm_num)) (by positivity))
        (by dsimp only [finiteMass]; positivity))
    have hdecaySize : Real.exp (-a' * u) * (1 + u) ≤ Ksize := by
      have he : 1 + a' * u ≤ Real.exp (a' * u) := by
        simpa only [add_comm] using Real.add_one_le_exp (a' * u)
      have hprod : 1 + u ≤ Ksize * (1 + a' * u) := by
        dsimp only [Ksize]
        have haCancel : (1 / a') * a' = 1 := one_div_mul_cancel ha'.ne'
        nlinarith only [haCancel, mul_nonneg ha'.le hu, (one_div_pos.mpr ha').le,
          congrArg (fun t : ℝ => t * u) haCancel]
      rw [neg_mul, Real.exp_neg, inv_mul_eq_div]
      exact (div_le_iff₀ (Real.exp_pos _)).2
        (hprod.trans (mul_le_mul_of_nonneg_left he hKsize))
    refine hscalar.trans ((le_div_iff₀ (by positivity : 0 < 1 + u)).2 ?_)
    calc
      V * finiteMass * (1 + u) =
          V * B * Real.exp (-b * Real.rpow β (2 / 5)) *
            (Real.exp (-a' * u) * (1 + u)) := by dsimp only [finiteMass]; ring
      _ ≤ V * B * Real.exp (-b * Real.rpow β (2 / 5)) * Ksize :=
        mul_le_mul_of_nonneg_left hdecaySize (by positivity)
      _ = (V * B * Ksize) * Real.exp (-b * Real.rpow β (2 / 5)) := by ring
      _ ≤ _ :=
        (mul_le_mul_of_nonneg_left (hdecay (min_le_left _ _)) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB'.le) (Real.exp_pos _).le)

end

end TiltedIsing.Impl.RG.Weak51

