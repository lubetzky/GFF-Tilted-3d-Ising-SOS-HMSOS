-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
public import TiltedIsing.Impl.Transfer.LastModeSourceFormula
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompactRoot
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarChart
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletScalar
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedRows
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteRadius
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarCollision
import TiltedIsing.Impl.Transfer.WitnessFirstStepCompactPressure
public import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastUniform
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastJets
import TiltedIsing.Impl.Transfer.WitnessMovingCompactCutoffJets
import TiltedIsing.Impl.Transfer.WitnessFirstStepUniformPlanarExterior
public import TiltedIsing.Impl.Transfer.WitnessMovingQuantitativeFirstIntegration
import TiltedIsing.Impl.RG.FirstStepFamilyExternalPeriodization
import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.FirstIntegrationExternalNode
import Mathlib.Tactic

/-! # Compact planar data at the selected moving first integration -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal ContDiff Topology FirstSourceGaussianBanach

private theorem movingFastUniformEnvelope {ι : Type*}
    (family : ι → DressedDispersionSourceFastFamily)
    (b C : ℝ) (hb : 0 < b) (hC : 0 < C)
    (hdecay : ∀ w z (x : HexCoord), ‖dressedSourceFastSpatialMatrixElement (family w) z x‖ ≤
      C * Real.exp (-b * Real.sqrt (momentumNorm (x.1, x.2)))) :
    ∃ (a G : ℝ) (k : HexCoord → ℝ), 0 < a ∧ 0 < G ∧
      (∀ x, 0 ≤ k x) ∧
      Summable (fun x => firstIntegrationTreeSpatialWeight a x * k x) ∧
      (∑' x, firstIntegrationTreeSpatialWeight a x * k x) ≤ G ∧
      ∀ w z, (∀ x, ‖dressedSourceFastSpatialMatrixElement (family w) z x‖ ≤ k x) ∧
        (∀ (J : Finset (Fin 3)) (c : Fin 3 → ℂ), (∀ r ∈ J, ‖c r‖ ≤ 1) →
          ∀ x, ‖∑ r ∈ J, c r * dressedSourceFastSpatialMatrixElement (family w) z
            (fatPatternSymbolNeighbor x r)‖ ≤ k x) := by
  let f : ℤ × ℤ → ℂ := fun x =>
    (C * Real.exp (-b * Real.sqrt (momentumNorm (x.1,x.2))) : ℝ)
  have hf (x : ℤ × ℤ) : ‖f x‖ =
      C * Real.exp (-b * Real.sqrt (momentumNorm (x.1,x.2))) := by
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨_, _, hbound⟩ := firstIntegrationExternalWeightedL1_le_of_decay b hb
  have hs : Summable (fun x => firstIntegrationSpatialWeight (b/2) x * ‖f x‖) := by
    apply (hbound 1 C (b/2) 0 (by norm_num) (by norm_num) hC.le
      (by simp) f ?_).1
    intro x
    simp [hf]
  let o : Fin 3 → ℤ × ℤ := ![(0,0),(1,0),(0,1)]
  have ho (r : Fin 3) (x : ℤ × ℤ) : fatPatternSymbolNeighbor x r = x + o r := by
    fin_cases r <;> simp [o, fatPatternSymbolNeighbor]
  let k : ℤ × ℤ → ℝ := fun x => ∑ r : Fin 3, ‖f (fatPatternSymbolNeighbor x r)‖
  have hk (x) : 0 ≤ k x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hshift (r : Fin 3) : Summable (fun x =>
      firstIntegrationSpatialWeight (b/2) x * ‖f (fatPatternSymbolNeighbor x r)‖) := by
    simp_rw [ho]
    exact firstIntegration_weightedSummable_shift (by positivity) hs (o r)
  have hsum : Summable (fun x => firstIntegrationSpatialWeight (b/2) x * k x) := by
    simpa only [k, Fin.sum_univ_three, mul_add] using
      ((hshift 0).add (hshift 1)).add (hshift 2)
  have htree : Summable (fun x => firstIntegrationTreeSpatialWeight (b/2) x * k x) := by
    apply (hsum.mul_left (Real.exp (b/2))).of_nonneg_of_le
      (fun x => mul_nonneg (Real.exp_pos _).le (hk x))
    intro x
    exact (mul_le_mul_of_nonneg_right
      (firstIntegrationTreeSpatialWeight_le (b/2) (by positivity) x) (hk x)).trans_eq
        (mul_assoc _ _ _)
  let G := (∑' x, firstIntegrationTreeSpatialWeight (b/2) x * k x) + 1
  have hmass : 0 ≤ ∑' x, firstIntegrationTreeSpatialWeight (b/2) x * k x :=
    tsum_nonneg fun x => mul_nonneg (Real.exp_pos _).le (hk x)
  refine ⟨b/2,G,k,by positivity,by dsimp [G]; linarith,hk,htree,
    by dsimp [G]; linarith,?_⟩
  intro w y
  have hdom (x) : ‖dressedSourceFastSpatialMatrixElement (family w) y x‖ ≤ ‖f x‖ := by
    rw [hf]
    exact hdecay w y x
  refine ⟨?_,?_⟩
  · intro x
    apply (hdom x).trans
    have hh := Finset.single_le_sum (fun (r : Fin 3) _ =>
      norm_nonneg (f (fatPatternSymbolNeighbor x r))) (Finset.mem_univ (0 : Fin 3))
    simpa [k,fatPatternSymbolNeighbor] using hh
  · intro J c hc x
    calc
      _ ≤ ∑ r ∈ J, ‖c r * dressedSourceFastSpatialMatrixElement (family w) y
          (fatPatternSymbolNeighbor x r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ J, ‖f (fatPatternSymbolNeighbor x r)‖ := by
        apply Finset.sum_le_sum
        intro r hr
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hc r hr)).trans (hdom _)
      _ ≤ k x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
        (fun _ _ _ => norm_nonneg _)

/-- The weighted rows, Gram mass, and exterior constants of the planar
first step are common across charts and cutoff radii above fixed positive
floors. Each output record retains its own radius and exact multipliers
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem lastMode_planarFirstStepData_uniform_of_indexedCutoffs {ι : Type*}
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (weight : ι → W) (family : ι → DressedDispersionSourceFastFamily)
    (s dMin : ℝ) (hs : 0 < s) (hdMin : 0 < dMin)
    (hscale : ∀ w, s ≤ (family w).s₀.val)
    (hchart : ∀ w, (family w).source.chart =
      kasteleynFamilyChart (weight w).val.toLiquidHoneycombWeights)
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
    witnessMovingFastAndWeightedMass_uniform_of_indexedCharts W hW weight family s 3 1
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
  obtain ⟨a, G, envelope, ha, hG, hn, he, hmass, hdom⟩ :=
    movingFastUniformEnvelope family a₀ M₀ ha₀ hM₀ hdecay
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

/-- Compact moving planar data for the actual prescribed exterior chart.
The same radius, profile, kernel and bare symbol are used as in the torus
first integration. The numerical class is common over the compact set;
the covariance and all exterior coefficients are those of the selected
weight (the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem lastMode_compactPlanarFirstStepData_of_selectedCutoff
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (family : K → DressedDispersionSourceFastFamily)
    (s d : ℝ) (hs : 0 < s) (hd : 0 < d)
    (hscale : ∀ w, s ≤ (family w).s₀.1)
    (hchart : ∀ w, (family w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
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
    lastMode_planarFirstStepData_uniform_of_indexedCutoffs K hK id family s d hs hd
      hscale hchart (fun _ => radius) cut hcut
  exact ⟨C radius, D, (hC radius).1, hD, A, a, M, hA, ha, hM,
    fun w z k _ => hfast w z k, hmass⟩

set_option backward.isDefEq.respectTransparency false in
/-- The selected cutoff supplies the compact planar vacuum, the colliding
lift estimate and the physical ultraviolet scalar on the very same moving
family. The planar density is chosen before the torus and twist, and the
ordinary first integration supplies the summability of the physical logarithm.
The finite scalar error retains the reciprocal square-root size bound.
The scalar estimate uses any planar data with the same weights and fast kernel
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingUltravioletVacuum_withSizeDecay_of_quantitativeCutoff
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds A)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
    ∃ dmax > 0, ∀ (family : K → DressedDispersionSourceFastFamily) (s d : ℝ)
        (_hs : 0 < s) (hd : 0 < d), d ≤ dmax →
      (∀ w, (family w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
      (∀ w, s ≤ (family w).s₀.1) →
      (∀ w, firstStepFamilyMovingSupportConstant (family w).source * (family w).s₀.1 ≤ d) →
      ∃ cut : K → TorusFirstStepCutoff,
        (∀ w β (ξ : Ξ) T y,
          witnessFirstStepQuantitativeCutoffFamily c d hc hd β ξ T
            w.val.toLiquidHoneycombWeights y = cut w) ∧
        (∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
          (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.1 = d ∧
          ∀ z k, physicalDispersionCutoff (sourceFastSetup (family w) z) k ≠ 0 →
            firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
              (2 * (cut w).cutoff.d.1) k = 1) ∧
        WitnessMovingFirstIntegrationCompactBound A marked K family cut c ∧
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
              ∀ hβ : β ∈ A.betaRange, ∀ ξ (hξ : ξ ∈ A.parameterRange),
                ∀ (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) w (member : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar) (x : HexCoord)
                  (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
                  let term := lastMode_movingPlanarVacuumRootTerm Q L M (D w) member x
                  Summable (fun i => ‖term i‖) ∧
                    ‖∑' i, term i‖ ≤ B * Real.exp (-rate * Real.rpow β (2 / 5)) ∧
                    ∀ H : ℝ, (∑' i, if H ≤ ∑ j, (2 * (rgPlanarPatternSize (i.2 j).1 : ℝ)) then
                      ENNReal.ofReal ‖term i‖ else 0) ≤
                        ENNReal.ofReal (Real.exp (-η * H) * (B * Real.exp (-rate * Real.rpow β (2 / 5))))) ∧
          (∃ B rate a : ℝ,
            0 < B ∧ 0 < rate ∧ 0 < a ∧ ∀ᶠ β : ℝ in atTop,
              ∀ hβ : β ∈ A.betaRange, ∀ ξ (hξ : ξ ∈ A.parameterRange),
                ∀ (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) w
                  (member : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar)
                  (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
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
          ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N : ℕ,
              ∀ ξ (hξ : ξ ∈ A.parameterRange) (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
                w (member : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar),
              let DW := D w
              ∀ {ι : Type*} {C' : FirstStepFamilyConstants} (planar : FirstStepFamilyData ι C')
                (planarMember : ι) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
              planar.weights = DW.weights →
              (∀ u, planar.covariance.kernel planarMember u = DW.covariance.kernel member u) →
              let Δ := ∑' i, lastMode_movingPlanarVacuumRootTerm Q L M planar planarMember 0 i
              let δ := Real.exp (-b * Real.rpow β (2 / 5))
              ‖Δ‖ ≤ B * δ ∧
              ∀ (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
              ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
              ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
                (∀ u, DW.covariance.kernel member u =
                  dressedSourceFastSpatialMatrixElement S.family S.member u) →
              ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (r : ℝ),
              let log := S.ultravioletSiteLog β ξ hT (cut w) r out
              (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) ∧
                WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member (cut w) y r out ∧
                ‖grassmannScalarPart d (∑' j, log j) - (rgTorusVolume T : ℂ) * Δ‖ ≤ B * δ / (1 + Real.sqrt (T.scale : ℝ)) := by
  obtain ⟨ε, hε, hselect⟩ := witnessMovingFirstIntegrationQuantitative_of_compactChart
    A marked hexistence hparity K hK c hc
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
  have hthin := lastMode_movingPlanarVacuum_uniform_of_compact_and_externalInputs
    A hexistence hparity K hK D (fun w => (hD w).1)
  refine ⟨cut, hcut, hgeometry, hfirst, C, D, hC, hD, hthin, ?_, ?_⟩
  · obtain ⟨B, rate, a, hB, hrate, ha, hcollision⟩ :=
      lastMode_movingPlanarVacuum_collidingMass_uniform_of_pressureFloor A hexistence hparity p hp C
    refine ⟨B, rate, a, hB, hrate, ha, ?_⟩
    filter_upwards [hcollision] with β hcollision
    intro hβ ξ hξ Q w member T hT y hy₀ hy₁ hy₂ x L M
    apply hcollision hβ ξ hξ Q (family w) (D w) ?_ L M T hT (cut w) ?_
      y hy₀ hy₁ hy₂ member member ((hD w).2.1 member) x
    · rw [(hD w).1]
      exact hpressure w w.property
    · exact (hgeometry w).1.trans (hD w).1.symm
  · obtain ⟨L, matching, B, b, a, hB, hb, ha, hroot⟩ :=
      lastMode_movingVacuum_rootDifference_uniform_of_compactCharts A hexistence hparity
        K family cut d c hd hc.le (fun w => ⟨(hgeometry w).1, (hgeometry w).2.1, (hgeometry w).2.2.1⟩)
        p Mext bExt hp hMext hbExt hpressure (fun w _ => hext w.toLiquidHoneycombWeights) hmargin
        Cfast a₀ M₀ hCfast ha₀ hM₀ hfast hmass D (fun w => (hD w).1)
    obtain ⟨B', b', _, hB', hb', _, hbulk⟩ := hthin
    obtain ⟨_, _, _, _, _, _, hfirst⟩ := hfirst
    let a' := a / 2
    have ha' : 0 < a' := half_pos ha
    let V := 12 * A.shapeConstant ^ 2 / a' ^ 4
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
    have hbareAux (F : DressedDispersionSourceFastFamily)
        (u : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (he : F = family w) :
        (sourceFastSetup F u).mu = kasteleynSymbol (cut w).cutoff.weights := by
      subst F
      rw [(hgeometry w).1]
      funext k
      change (family w).source.chart.D.μ (physicalPlaneToComplex k) = _
      simpa only [hchart w, kasteleynFamilyChart] using
        kasteleynBareDispersion_plane w.val.toLiquidHoneycombWeights k
    have hfAux (F : DressedDispersionSourceFastFamily)
        (u : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (he : F = family w) :
        let moment := firstSourceExternalMomentSeries
          (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T F u y))
          (witnessSpatialInteraction A β ξ hT (cut w) y c out)
        (∀ U, Summable (fun j => ‖(monomialBasis degree).coord U
          (firstSourceOrdinaryLogCoefficient moment j)‖)) ∧
          WitnessMovingOrdinaryTupleSummable A β ξ hT F u (cut w) y c out := by
      subst F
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
    change _ ≤ V * finiteMass at hscalar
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
/-- The compact cutoff readout with the size-independent ultraviolet
scalar bound used by the normalization preflight. -/
theorem lastMode_movingUltravioletVacuum_uniform_of_quantitativeCutoff
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds A)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
    ∃ dmax > 0, ∀ (family : K → DressedDispersionSourceFastFamily) (s d : ℝ)
        (_hs : 0 < s) (hd : 0 < d), d ≤ dmax →
      (∀ w, (family w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
      (∀ w, s ≤ (family w).s₀.1) →
      (∀ w, firstStepFamilyMovingSupportConstant (family w).source * (family w).s₀.1 ≤ d) →
      ∃ cut : K → TorusFirstStepCutoff,
        (∀ w β (ξ : Ξ) T y,
          witnessFirstStepQuantitativeCutoffFamily c d hc hd β ξ T
            w.val.toLiquidHoneycombWeights y = cut w) ∧
        (∀ w, (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
          (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.1 = d ∧
          ∀ z k, physicalDispersionCutoff (sourceFastSetup (family w) z) k ≠ 0 →
            firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
              (2 * (cut w).cutoff.d.1) k = 1) ∧
        WitnessMovingFirstIntegrationCompactBound A marked K family cut c ∧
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
              ∀ hβ : β ∈ A.betaRange, ∀ ξ (hξ : ξ ∈ A.parameterRange),
                ∀ (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) w (member : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar) (x : HexCoord)
                  (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
                  let term := lastMode_movingPlanarVacuumRootTerm Q L M (D w) member x
                  Summable (fun i => ‖term i‖) ∧
                    ‖∑' i, term i‖ ≤ B * Real.exp (-rate * Real.rpow β (2 / 5)) ∧
                    ∀ H : ℝ, (∑' i, if H ≤ ∑ j, (2 * (rgPlanarPatternSize (i.2 j).1 : ℝ)) then
                      ENNReal.ofReal ‖term i‖ else 0) ≤
                        ENNReal.ofReal (Real.exp (-η * H) * (B * Real.exp (-rate * Real.rpow β (2 / 5))))) ∧
          (∃ B rate a : ℝ,
            0 < B ∧ 0 < rate ∧ 0 < a ∧ ∀ᶠ β : ℝ in atTop,
              ∀ hβ : β ∈ A.betaRange, ∀ ξ (hξ : ξ ∈ A.parameterRange),
                ∀ (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) w
                  (member : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar)
                  (T : RGTorusShape) (hT : T ∈ A.tori) (y : Fin 3 → ℂ),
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
          ∃ B b : ℝ, 0 < B ∧ 0 < b ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N : ℕ,
              ∀ ξ (hξ : ξ ∈ A.parameterRange) (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
                w (member : DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar),
              let DW := D w
              ∀ {ι : Type*} {C' : FirstStepFamilyConstants} (planar : FirstStepFamilyData ι C')
                (planarMember : ι) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching),
              planar.weights = DW.weights →
              (∀ u, planar.covariance.kernel planarMember u = DW.covariance.kernel member u) →
              let Δ := ∑' i, lastMode_movingPlanarVacuumRootTerm Q L M planar planarMember 0 i
              let δ := Real.exp (-b * Real.rpow β (2 / 5))
              ‖Δ‖ ≤ B * δ ∧
              ∀ (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
              ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
              ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
                (∀ u, DW.covariance.kernel member u =
                  dressedSourceFastSpatialMatrixElement S.family S.member u) →
              ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (r : ℝ),
              let log := S.ultravioletSiteLog β ξ hT (cut w) r out
              (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) ∧
                WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member (cut w) y r out ∧
                ‖grassmannScalarPart d (∑' j, log j) - (rgTorusVolume T : ℂ) * Δ‖ ≤ B * δ := by
  obtain ⟨dmax, hdmax, h⟩ :=
    lastMode_movingUltravioletVacuum_withSizeDecay_of_quantitativeCutoff A marked hexistence
      hparity K hK c hc
  refine ⟨dmax, hdmax, ?_⟩
  intro family s d hs hd hcap hchart hscale hsupport
  obtain ⟨cut, hcut, hgeometry, hfirst, C, D, hC, hD, hbulk, hcollision, B, b, hB, hb, hread⟩ :=
    h family s d hs hd hcap hchart hscale hsupport
  refine ⟨cut, hcut, hgeometry, hfirst, C, D, hC, hD, hbulk, hcollision, B, b, hB, hb, ?_⟩
  filter_upwards [hread] with β hread
  intro hβ
  obtain ⟨N, hread⟩ := hread hβ
  refine ⟨N, ?_⟩
  intro ξ hξ Q w member DW ι C' planar planarMember L M hw hkernel Δ δ
  obtain ⟨hvacuum, hfinite⟩ := hread ξ hξ Q w member planar planarMember L M hw hkernel
  refine ⟨hvacuum, fun T hT hN y hy S hS hmember degree out r => ?_⟩
  obtain ⟨hlog, htuple, herror⟩ := hfinite T hT hN y hy S hS hmember out r
  exact ⟨hlog, htuple, herror.trans (div_le_self (mul_nonneg hB.le (Real.exp_pos _).le)
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)))⟩

end TiltedIsing.Impl.Transfer
