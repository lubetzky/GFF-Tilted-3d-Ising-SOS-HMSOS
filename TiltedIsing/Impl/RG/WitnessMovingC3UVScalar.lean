-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingC3UVInputs
public import TiltedIsing.Impl.RG.WitnessMovingDiagQuantitative
import TiltedIsing.Impl.Transfer.WitnessMovingMatchedChart
import Mathlib.Tactic

/-! # Finite-torus ultraviolet scalar estimates for the C.3 profile -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology Dimers Grassmann Lozenge Transfer Packet3
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach ContDiff Topology

noncomputable section

/-- Select the quantitative pressure cutoff and compact moving first integration on the C.3 chart. -/
theorem witnessMovingFirstIntegrationQuantitative_of_compactChart_diagC3
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (hHpos : 0 < F.shapeConstant) (m : CoefficientRgMarkedEnvelopeFamily F)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
    ∃ ε > 0, ∀ (family : K → DressedDispersionSourceFastFamily) (s d : ℝ)
      (_hs : 0 < s) (hd : 0 < d), d ≤ ε →
      (∀ w, (family w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart) →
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
      fun z k hk => witnessMoving_cutoffPlateau_of_supportScaleC3 _ _ _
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
      simpa only [hchart w, kasteleynDressedDispersionSourceDataC3, kasteleynDressedDispersionSourceData,
        kasteleynFamilyChart] using
        kasteleynBareDispersion_plane w.val.toLiquidHoneycombWeights k
    refine witnessMovingFirstIntegrationCompact_of_uniformKernels_diag F hHpos m hexistence hparity
      K family cut d c hd hc hcut hbare p M b hp hM hb hpress
      (fun w _ => hext w.toLiquidHoneycombWeights) hmargin ?_
    obtain ⟨_, a, Mrow, _, ha, hMrow, _, hMass⟩ :=
      witnessMovingFastAndWeightedMass_uniform_of_indexedChartsC3 K hK id family s 3 1
        hs (by norm_num) one_pos hscale hchart (fun w n k => by
          have hfac : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
          exact (lastMode_kasteleynSymbol_iteratedFDeriv_le_three _ n k).trans (by
            simp only [one_pow, mul_one]
            nlinarith))
    exact ⟨a, Mrow, ha, hMrow, hMass⟩

set_option backward.isDefEq.respectTransparency false in
/-- Compare the physical ultraviolet scalar with the planar vacuum with an explicit size decay. -/
theorem lastMode_movingUltravioletVacuum_withSizeDecay_of_quantitativeCutoff_diagC3
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (hHpos : 0 < F.shapeConstant) (m : CoefficientRgMarkedEnvelopeFamily F)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
    ∃ dmax > 0, ∀ (family : K → DressedDispersionSourceFastFamily) (s d : ℝ)
        (_hs : 0 < s) (hd : 0 < d), d ≤ dmax →
      (∀ w, (family w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart) →
      (∀ w, s ≤ (family w).s₀.1) →
      (∀ w, firstStepFamilyMovingSupportConstant (family w).source * (family w).s₀.1 ≤ d) →
      ∃ cut : K → TorusFirstStepCutoff,
        (∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
          (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.1 = d ∧
          ∀ z k, physicalDispersionCutoff (sourceFastSetup (family w) z) k ≠ 0 →
            firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
              (2 * (cut w).cutoff.d.1) k = 1) ∧
        ∃ (C : FirstStepFamilyConstants)
          (D : (w : K) → FirstStepFamilyData
            (DressedSourceParameter (family w).s₀.val (family w).bStar) C),
          (∀ w, (D w).weights = w.val.toLiquidHoneycombWeights ∧
            (∀ z x, (D w).covariance.kernel z x = dressedSourceFastSpatialMatrixElement (family w) z x)) ∧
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
  obtain ⟨ε, hε, hselect⟩ := witnessMovingFirstIntegrationQuantitative_of_compactChart_diagC3 F hHpos m hexistence hparity K hK c hc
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
    lastMode_compactPlanarFirstStepData_of_selectedCutoffC3
      K hK family s d hs hd hscale hchart cut hgeometry hdhalf
  have hthin := lastMode_movingPlanarVacuum_uniform_of_compact_and_externalInputs_diag F hexistence hparity K hK D (fun w => (hD w).1)
  refine ⟨cut, hgeometry, C, D, fun w => ⟨(hD w).1, (hD w).2.1⟩, ?_⟩
  obtain ⟨L, matching, B, b, a, hB, hb, ha, hroot⟩ :=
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
    simpa only [hchart w, kasteleynDressedDispersionSourceDataC3, kasteleynDressedDispersionSourceData,
        kasteleynFamilyChart] using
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

set_option backward.isDefEq.respectTransparency false in
/-- Use the torus-size threshold to pay the stipulated native temperature rate. -/
theorem lastMode_sampledCompactUltravioletScalar_at_nativeRate_of_physicalCutoff_diagC3
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (hHpos : 0 < F.shapeConstant) (m : CoefficientRgMarkedEnvelopeFamily F)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (c : {x : ℝ // 0 < x}) :
    ∃ dFirst > 0, ∀ (E : W → DressedDispersionSourceExactZeroFamily) (s : ℝ),
      0 < s → (∀ w, s ≤ (E w).s₀.val) →
      (∀ w, (E w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart) →
      ∀ (C₁ : FirstStepFamilyConstants), C₁.scale ≤ dFirst →
      (∀ w, firstStepFamilyMovingSupportConstant (E w).source * (E w).s₀.val ≤ C₁.scale) →
      ∀ (cut : W → TorusFirstStepCutoff),
      (∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
        (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.val = C₁.scale) →
      (∀ (w : W) (z : DressedSourceParameter (E w).s₀.val (E w).bStar) k,
        physicalDispersionCutoff ((E w).physicalSetup z) k ≠ 0 →
        firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
          (2 * (cut w).cutoff.d.val) k = 1) ∧
      ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ Cd cd : ℝ, 0 < Cd →
        ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange, ∃ N : ℕ,
        ∀ ξ (hξ : ξ ∈ (F.slice β).parameterRange) (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
          (w : W) (z : DressedSourceParameter (E w).s₀.val (E w).bStar)
          {ι : Type*} (K : FirstStepFamilyData ι C₁) (member : ι)
          (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching),
        K.weights = w.val.toLiquidHoneycombWeights →
        (∀ x, K.covariance.kernel member x = dressedSourceFastSpatialMatrixElement (E w).toFast z x) →
        let Δuv := ∑' i, lastMode_movingPlanarVacuumRootTerm Q L packing K member 0 i
        let δ := Real.exp (-b * Real.rpow β (2 / 5))
        ‖Δuv‖ ≤ B * δ ∧
        ∀ (T : RGTorusShape) (hT : T ∈ (F.slice β).tori), N ≤ T.scale →
          ∀ y (hy : IsUnitTwist y) (S : LastModeMovingCoordinates T y),
          (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
            DressedSourceParameter G.s₀.val G.bStar) = ⟨(E w).toFast, z⟩ →
          let out := torusFirstStepImageSiteEquiv T
          let log := S.ultravioletSiteLog β ξ hT (cut w) c.val out
          (∀ U, Summable (fun j => ‖(monomialBasis (torusFirstStepSiteCount T)).coord U (log j)‖)) ∧
          WitnessMovingOrdinaryTupleSummable (F.slice β) β ξ hT S.family S.member (cut w) y c.val out ∧
          ‖grassmannScalarPart (torusFirstStepSiteCount T) (∑' j, log j) -
            (rgTorusVolume T : ℂ) * Δuv‖ ≤ coefficientRgMovingScale Cd cd β := by
  obtain ⟨dFirst, hdFirst, hFirst⟩ :=
    lastMode_movingUltravioletVacuum_withSizeDecay_of_quantitativeCutoff_diagC3 F hHpos m hexistence hparity
      W hW c.val c.property
  refine ⟨dFirst, hdFirst, ?_⟩
  intro E s hs hfloor hchart C₁ hFirst' hSupport cut hcut
  obtain ⟨cut', hCut', _, D, hD, B, b, hB, hb, hScalar⟩ :=
    hFirst (fun w => (E w).toFast) s C₁.scale hs C₁.scale_pos hFirst' hchart hfloor hSupport
  have hEq : cut' = cut := by
    funext w
    exact witnessMoving_torusFirstStepCutoff_eq_of_profile (cut' w) (cut w)
      ((hCut' w).1.trans (hcut w).1.symm)
      ((hCut' w).2.2.1.trans (hcut w).2.2.symm)
      ((hCut' w).2.1.trans (hcut w).2.1.symm)
  subst cut'
  refine ⟨fun w z k hk => (hCut' w).2.2.2 z k hk, B, b, hB, hb, ?_⟩
  intro Cd cd hCd
  filter_upwards [hScalar] with β hScalar
  intro hβ
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
  obtain ⟨N, hScalar⟩ := hScalar hβ
  let native := coefficientRgMovingScale Cd cd β
  have hNative : 0 < native := mul_pos hCd (Real.exp_pos _)
  let q := B * Real.exp (-b * Real.rpow β (2 / 5)) / native
  have hq : 0 ≤ q := div_nonneg (mul_nonneg hB.le (Real.exp_pos _).le) hNative.le
  obtain ⟨Nnative, hNnative⟩ := exists_nat_ge (q ^ 2)
  refine ⟨max N Nnative, ?_⟩
  intro ξ hξ Q w z ι K member L packing hW hCov Δuv δ
  have hKer (x : HexCoord) : K.covariance.kernel member x = (D w).covariance.kernel z x :=
    (hCov x).trans ((hD w).2 z x).symm
  obtain ⟨hBulk, hFinite⟩ :=
    hScalar ξ hξ Q w z K member L packing (hW.trans (hD w).1.symm) hKer
  refine ⟨hBulk, ?_⟩
  intro T hT hN y hy S hSame out
  have hfamily : S.family = (E w).toFast := congrArg Sigma.fst hSame
  have hCov' (x : HexCoord) :
      (D w).covariance.kernel z x = dressedSourceFastSpatialMatrixElement S.family S.member x :=
    ((hD w).2 z x).trans ((congrArg (fun p : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar =>
      dressedSourceFastSpatialMatrixElement p.1 p.2 x) hSame).symm)
  obtain ⟨hLog, hTuple, hError⟩ :=
    hFinite T hT ((le_max_left _ _).trans hN) y hy S hfamily hCov' out c.val
  have hsize : q ^ 2 ≤ (T.scale : ℝ) :=
    hNnative.trans (by exact_mod_cast (le_max_right N Nnative).trans hN)
  have hroot : q ≤ Real.sqrt (T.scale : ℝ) :=
    (Real.le_sqrt hq (by positivity)).2 hsize
  refine ⟨hLog, hTuple, hError.trans ?_⟩
  change B * Real.exp (-b * Real.rpow β (2 / 5)) / (1 + Real.sqrt (T.scale : ℝ)) ≤ native
  apply (div_le_iff₀ (by positivity)).2
  rw [mul_comm native]
  exact (div_le_iff₀ hNative).1 (hroot.trans (le_add_of_nonneg_left zero_le_one))

end

end TiltedIsing.Impl.RG.Weak51
