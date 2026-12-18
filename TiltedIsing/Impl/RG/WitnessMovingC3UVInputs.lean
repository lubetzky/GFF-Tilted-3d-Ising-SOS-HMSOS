-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarSelected
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3MatchedAssembly
import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastJets
import TiltedIsing.Impl.Transfer.WitnessMovingCompactCutoffJets
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformPlanarExterior
import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization
import TiltedIsing.Impl.RG.CoefficientRgPhysicalMovingFastScaledRows
import Mathlib.Tactic

/-! # Exterior plateau and weighted planar rows on C.3 charts -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Lozenge Grassmann Transfer Packet3
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)
open scoped Classical ENNReal ContDiff Topology FirstSourceGaussianBanach

/-- The exterior profile is one on the moving C.3 cutoff support. -/
theorem witnessMoving_cutoffPlateau_of_supportScaleC3    (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
    (cut : TorusFirstStepCutoff)
    (hchart : F.source.chart = (kasteleynDressedDispersionSourceDataC3 w).chart)
    (hw : cut.cutoff.weights = w) (hp : cut.profile = firstParametersProfile)
    (hsep : 6 * cut.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖)
    (hscale : firstStepFamilyMovingSupportConstant F.source * F.s₀.1 ≤ cut.cutoff.d.1)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (k : ℝ × ℝ)
    (hk : physicalDispersionCutoff (sourceFastSetup F z) k ≠ 0) :
    firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun
      (2 * cut.cutoff.d.1) k = 1 := by
  obtain ⟨t, m, n, hrepr, hsupport⟩ := firstStepFamilyMoving_support_lift F z k hk
  have hplus : Complex.equivRealProd (F.source.chart.p 0) = liquidRootPlus w := by
    simp [hchart, kasteleynDressedDispersionSourceDataC3, kasteleynDressedDispersionSourceData, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
  have hminus : Complex.equivRealProd (F.source.chart.p 1) = liquidRootMinus w := by
    simp [hchart, kasteleynDressedDispersionSourceDataC3, kasteleynDressedDispersionSourceData, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
  rw [hplus, hminus] at hsupport
  have hd := cut.cutoff.d.property
  have hball := hsupport.imp (fun h => h.trans hscale) (fun h => h.trans hscale)
  have hboundary := cut.externalSupportInsideFourierBoundary
  rw [hw] at hboundary
  rw [hw, hp, hrepr]
  exact firstStepFamilyPeriodicExternal_one_of_lift w
    firstParametersProfile.support firstParametersProfile.plateau (by positivity) hboundary
    (by linarith only [hsep]) t m n (hball.imp (fun h => h.trans (by linarith)) (fun h => h.trans (by linarith)))

/-- Common fast-symbol and weighted row estimates for indexed C.3 charts. -/
theorem witnessMovingFastAndWeightedMass_uniform_of_indexedChartsC3 {ι : Type*}
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (weight : ι → K) (family : ι → DressedDispersionSourceFastFamily)
    (s N R : ℝ) (hs : 0 < s) (hN : 0 < N) (hR : 0 < R)
    (hscale : ∀ i, s ≤ (family i).s₀.1)
    (hchart : ∀ i, (family i).source.chart =
      (kasteleynDressedDispersionSourceDataC3 (weight i).val.toLiquidHoneycombWeights).chart)
    (hbare : ∀ (w : K) n k,
      ‖iteratedFDeriv ℝ n (kasteleynSymbol w.val.toLiquidHoneycombWeights) k‖ ≤
        N * R ^ n * (Nat.factorial n : ℝ)^2) :
    ∃ C a M : ℝ, 0 < C ∧ 0 < a ∧ 0 < M ∧
      (∀ i z k, ‖movingFastCovarianceSymbol (sourceFastSetup (family i) z) k‖ ≤ C) ∧
      ∀ i z,
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖dressedSourceFastSpatialMatrixElement (family i) z x‖) ∧
      firstStepPlanarWeightedNorm a (dressedSourceFastSpatialMatrixElement (family i) z) ≤ M := by
  have hμ (i : ι) (z : DressedSourceParameter (family i).toSmall.s₀.1 (family i).toSmall.bStar) :
      (sourceFastSetup (family i) z).mu = kasteleynSymbol (weight i).val.toLiquidHoneycombWeights := by
    funext k
    change (family i).source.chart.D.μ (physicalPlaneToComplex k) = _
    simpa only [hchart i, kasteleynDressedDispersionSourceDataC3, kasteleynDressedDispersionSourceData, kasteleynFamilyChart] using
      kasteleynBareDispersion_plane (weight i).val.toLiquidHoneycombWeights k
  have hp (i : ι) : Complex.equivRealProd ((family i).source.chart.p 0) =
      liquidRootPlus (weight i).val.toLiquidHoneycombWeights := by
    simp [hchart i, kasteleynDressedDispersionSourceDataC3, kasteleynDressedDispersionSourceData, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
      Complex.equivRealProd]
  have hm (i : ι) : Complex.equivRealProd ((family i).source.chart.p 1) =
      liquidRootMinus (weight i).val.toLiquidHoneycombWeights := by
    simp [hchart i, kasteleynDressedDispersionSourceDataC3, kasteleynDressedDispersionSourceData, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex,
      Complex.equivRealProd]
  obtain ⟨δ,hδ,hplateau⟩ :=
    witnessMoving_symbolSublevel_uniform_of_indexedCharts K hK weight family s hs hscale hμ hp hm
  have hχ := witnessMovingCutoff_gevrey_uniform family s hs hscale unitProfile
    TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey (fun i => by rw [hchart i]; rfl)
  obtain ⟨hsmooth,A,B,hA,hB,hjets⟩ := witnessMovingFast_coordinateJets_of_cutoffAndPlateau
    family N R δ hN hR hδ (fun i z n k => by rw [hμ i z]; exact hbare (weight i) n k) hχ hplateau
  obtain ⟨a, M, ha, hM, hmass⟩ :=
    witnessMovingFastWeightedMass_of_coordinateJets family A B hA hB hsmooth
      (fun w z k _ m n => hjets w z k m n)
  refine ⟨A, a, M, hA, ha, hM, fun w z k => ?_, hmass⟩
  simpa [shellMultiPartial, shellPartialXIterate, shellPartialYIterate] using hjets w z k 0 0

/-- Planar first-step data built on the same fast family and exterior cutoff. -/
theorem lastMode_planarFirstStepData_uniform_of_indexedCutoffsC3 {ι : Type*}
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (weight : ι → W) (family : ι → DressedDispersionSourceFastFamily)
    (s dMin : ℝ) (hs : 0 < s) (hdMin : 0 < dMin)
    (hscale : ∀ w, s ≤ (family w).s₀.val)
    (hchart : ∀ w, (family w).source.chart =
      (kasteleynDressedDispersionSourceDataC3 (weight w).val.toLiquidHoneycombWeights).chart)
    (d : ι → Set.Icc dMin (1 / 2 : ℝ)) (cut : ι → TorusFirstStepCutoff)
    (hcut : ∀ w, (cut w).cutoff.weights = (weight w).val.toLiquidHoneycombWeights ∧
      (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.val = (d w).val ∧
      ∀ z k, physicalDispersionCutoff (sourceFastSetup (family w) z) k ≠ 0 →
        firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
          (2 * (cut w).cutoff.d.val) k = 1) :
    ∃ A a M : ℝ, 0 < A ∧ 0 < a ∧ 0 < M ∧
      (∀ w z k, ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ A) ∧
      (∀ w z, Summable (fun x => firstIntegrationSpatialWeight a x *
          ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
        firstStepPlanarWeightedNorm a (dressedSourceFastSpatialMatrixElement (family w) z) ≤ M) ∧
      ∃ rowExponent rowMass extExponent extMass : ℝ,
      ∃ C : Set.Icc dMin (1 / 2 : ℝ) → FirstStepFamilyConstants,
      ∃ D : (w : ι) → FirstStepFamilyData
        (DressedSourceParameter (family w).s₀.val (family w).bStar) (C (d w)),
        (∀ r, (C r).scale = r.val ∧ (C r).ordinaryMass = A + 1 ∧
          (C r).rowExponent = rowExponent ∧ (C r).rowMass = rowMass ∧
          (C r).externalExponent = extExponent ∧ (C r).externalMass = extMass) ∧
        ∀ w, (D w).weights = (weight w).val.toLiquidHoneycombWeights ∧
          (∀ z x, (D w).covariance.kernel z x =
            dressedSourceFastSpatialMatrixElement (family w) z x) ∧
          (∀ z k, (D w).externalMultiplier z k =
            firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
              (2 * (cut w).cutoff.d.val) k) := by
  let wt (w : ι) := (weight w).val.toLiquidHoneycombWeights
  let ζ := firstParametersProfile
  obtain ⟨A, a₀, M₀, hA, ha₀, hM₀, hnorm, hweightedMass⟩ :=
    witnessMovingFastAndWeightedMass_uniform_of_indexedChartsC3 W hW weight family s 3 1
      hs (by norm_num) one_pos hscale hchart (fun w n k => by
        have hn : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        simpa only [one_pow, mul_one] using
          (lastMode_kasteleynSymbol_iteratedFDeriv_le_three w.val.toLiquidHoneycombWeights n k).trans
            (by nlinarith only [hn, sq_nonneg ((n.factorial : ℝ) - 1)]))
  have hcov (w : ι) := firstStepFamilyMoving_covariance_of_supBound (family w) hA.le
    (fun z k _ => hnorm w z k)
  choose cov hsymbol hmult hcovCut using hcov
  have hkernel (w : ι) (z : DressedSourceParameter (family w).toSmall.s₀.val (family w).toSmall.bStar)
      (x : HexCoord) : (cov w).kernel z x = dressedSourceFastSpatialMatrixElement (family w) z x := by
    change normalizedFourierInverse ((cov w).multiplier z) x = _
    rw [hmult w]
    exact (firstStepFamilyMoving_normalizedInverse (family w) z x).symm
  have hdecay (w : ι) (z : DressedSourceParameter (family w).s₀.val (family w).bStar)
      (x : HexCoord) :
      ‖dressedSourceFastSpatialMatrixElement (family w) z x‖ ≤
        M₀ * Real.exp (-a₀ * Real.sqrt (momentumNorm (x.1, x.2))) := by
    have h := ((hweightedMass w z).1.le_tsum x
      (fun y _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).trans (hweightedMass w z).2
    have hexp := Real.exp_pos (a₀ * Real.sqrt (momentumNorm (x.1, x.2)))
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    apply (le_div_iff₀ hexp).mpr
    rw [mul_comm]
    exact h
  let a := a₀ / 2
  obtain ⟨G, envelope, hG, hn, he, hmass, hdom⟩ :=
    coefficientRgMovingFastRows_of_decay family (A := M₀ / 4) (by positivity) ha₀
      (fun w z x => by
        simpa only [show 4 * (M₀ / 4) = M₀ by ring] using hdecay w z x)
  have ha : 0 < a := half_pos ha₀
  obtain ⟨E, b, hE, hb, hext⟩ := witnessFirstStep_planarExterior_uniform ζ.gevrey ζ.support
  let aExt := b * Real.sqrt (2 * dMin) / 2
  have haExt : 0 < aExt := by dsimp [aExt]; positivity
  let C (r : Set.Icc dMin (1 / 2 : ℝ)) : FirstStepFamilyConstants :=
    { toFirstStepFamilyGramConstants := ⟨A + 1, by positivity⟩
      scale := r.val
      scale_pos := hdMin.trans_le r.property.1
      scale_le_half := r.property.2
      externalExponent := aExt
      externalExponent_pos := haExt
      externalMass := 2 * E
      externalMass_pos := by positivity
      rowExponent := a
      rowExponent_pos := ha
      rowMass := G
      rowMass_pos := hG }
  have hbare (w : ι) : (cov w).symbol = kasteleynSymbol (wt w) := by
    rw [hsymbol w, hchart w]
    exact funext fun k => kasteleynBareDispersion_plane (wt w) k
  have hdBoundary (w : ι) : 2 * (d w).val < firstIntegrationBoundaryScale (wt w) := by
    simpa only [(hcut w).1, (hcut w).2.2.1, wt] using (cut w).externalSupportInsideFourierBoundary
  have hd (w : ι) : 0 < 2 * (d w).val :=
    mul_pos (by norm_num) (hdMin.trans_le (d w).property.1)
  have hExt (w : ι) (j : Fin 2) := hext (wt w) (2 * (d w).val) (hd w)
    (by linarith only [(d w).property.2]) j aExt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (d w).property.1 (by norm_num))) hb.le)
      (by norm_num))
  have hF (w : ι) := firstStepFamily_periodicExternal_fourier (wt w) ζ.support
    (hd w) (hdBoundary w)
  let D (w : ι) : FirstStepFamilyData
      (DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar) (C (d w)) :=
    { weights := wt w
      covariance := cov w
      symbol_eq := hbare w
      externalMultiplier := fun _ => firstStepFamilyPeriodicExternal (wt w) ζ.toFun (2 * (d w).val)
      external_plateau := by
        intro z k hk
        have hne : physicalDispersionCutoff (sourceFastSetup (family w) z) k ≠ 0 := by
          intro h
          apply hk
          rw [hcovCut w]
          simp [h]
        have h := (hcut w).2.2.2 z k hne
        simpa only [(hcut w).1, (hcut w).2.1, (hcut w).2.2.1] using h
      externalKernel := fun _ => firstIntegrationExternalKernel (wt w) ζ.toFun (2 * (d w).val) 0
      external_fourier := fun _ x => by
        simpa only [Fin.val_zero, pow_zero, one_mul] using hF w 0 x
      externalInterior := fun _ => firstIntegrationExternalKernel (wt w) ζ.toFun (2 * (d w).val) 1
      external_interior_fourier := fun _ x => by
        rw [hbare w]
        simpa only [Fin.val_one, pow_one] using hF w 1 x
      external_neighbor := fun _ =>
        firstIntegrationExternalKernel_neighbor (wt w) ζ.gevrey.1
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ζ.support)
          (2 * (d w).val) (hd w)
      external_summable := fun _ => (hExt w 0).1
      external_mass := fun _ => by
        change _ ≤ 2 * E
        have h := (hExt w 0).2
        simp only [Fin.val_zero, pow_zero, mul_one] at h
        linarith
      external_interior_summable := fun _ => (hExt w 1).1
      external_interior_mass := fun _ => by
        change _ ≤ 2 * E * (d w).val
        convert (hExt w 1).2 using 1
        simp only [Fin.val_one, pow_one]
        ring
      envelope := envelope
      envelope_nonneg := hn
      envelope_summable := he
      envelope_mass := hmass
      ordinary_le := by
        intro z x
        change ‖(cov w).kernel z x‖ ≤ envelope x
        rw [hkernel w z x]
        exact (hdom w z).1 x
      restricted_le := by
        intro z J c hc x
        change ‖∑ r ∈ J, c r * (cov w).kernel z (fatPatternSymbolNeighbor x r)‖ ≤ envelope x
        simp_rw [hkernel w z]
        exact (hdom w z).2 J c hc x }
  refine ⟨A, a₀, M₀, hA, ha₀, hM₀, hnorm, hweightedMass,
    a, G, aExt, 2 * E, C, D, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun w => ⟨rfl, hkernel w, ?_⟩⟩
  intro z k
  dsimp only [D]
  rw [(hcut w).1, (hcut w).2.1, (hcut w).2.2.1]

/-- Specialize the planar data to a common exterior radius. -/
theorem lastMode_compactPlanarFirstStepData_of_selectedCutoffC3    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (family : K → DressedDispersionSourceFastFamily)
    (s d : ℝ) (hs : 0 < s) (hd : 0 < d)
    (hscale : ∀ w, s ≤ (family w).s₀.1)
    (hchart : ∀ w, (family w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart)
    (cut : K → TorusFirstStepCutoff)
    (hcut : ∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.1 = d ∧
      ∀ z k, physicalDispersionCutoff (sourceFastSetup (family w) z) k ≠ 0 →
        firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
          (2 * (cut w).cutoff.d.1) k = 1)
    (hdhalf : d ≤ 1 / 2) :
    ∃ C : FirstStepFamilyConstants,
      ∃ D : (w : K) → FirstStepFamilyData
        (DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar) C,
      C.scale = d ∧ (∀ w, (D w).weights = w.val.toLiquidHoneycombWeights ∧
        (∀ z x, (D w).covariance.kernel z x = dressedSourceFastSpatialMatrixElement (family w) z x) ∧
        (∀ z k, (D w).externalMultiplier z k =
          firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
            (2 * (cut w).cutoff.d.1) k)) ∧
      ∃ A a M : ℝ, 0 < A ∧ 0 < a ∧ 0 < M ∧
        (∀ w z, ∀ k ∈ momentumSquare,
          ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ A) ∧
        (∀ w z, Summable (fun x => firstIntegrationSpatialWeight a x *
            ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
          firstStepPlanarWeightedNorm a (dressedSourceFastSpatialMatrixElement (family w) z) ≤ M) := by
  let radius : Set.Icc d (1 / 2 : ℝ) := ⟨d, le_rfl, hdhalf⟩
  obtain ⟨A, a, M, hA, ha, hM, hfast, hmass, _, _, _, _, C, D, hC, hD⟩ :=
    lastMode_planarFirstStepData_uniform_of_indexedCutoffsC3 K hK id family s d hs hd
      hscale hchart (fun _ => radius) cut hcut
  exact ⟨C radius, D, (hC radius).1, hD, A, a, M, hA, ha, hM,
    fun w z k _ => hfast w z k, hmass⟩

end TiltedIsing.Impl.RG.Weak51
