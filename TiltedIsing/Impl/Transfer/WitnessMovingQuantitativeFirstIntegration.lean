-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMovingQuantitativeCutoff
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegrationCompact
import TiltedIsing.Impl.RG.FirstStepFamilyMovingData
import Mathlib.Tactic

/-! # The compact moving witness estimate at the quantitative cutoff -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

/-- The compact moving witness norm estimate at the quantitative selector.
The Kasteleyn chart and outer-scale floor control the physical fast kernel.
The exterior mass and pressure margin come from the uniform bare estimates.
The radius also makes the exterior multiplier one on the moving support
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]; Proposition 5.46 [`prop:witness-first-integration`]). -/
theorem witnessMovingFirstIntegrationQuantitative_of_compactChart
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
    ∃ ε > 0, ∀ (family : K → DressedDispersionSourceFastFamily) (s d : ℝ)
      (_hs : 0 < s) (hd : 0 < d), d ≤ ε →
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
        WitnessMovingFirstIntegrationCompactBound D marked K family cut c := by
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
    refine witnessMovingFirstIntegrationCompact_of_uniformKernels D marked hexistence hparity
      K family cut d c hd hc hcut hbare p M b hp hM hb hpress
      (fun w _ => hext w.toLiquidHoneycombWeights) hmargin ?_
    refine witnessMovingFastWeightedMass_uniform K hK family s 3 1 hs (by norm_num)
      one_pos hscale hchart ?_
    intro w n k
    have hfac : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
    exact (lastMode_kasteleynSymbol_iteratedFDeriv_le_three _ n k).trans (by
      simp only [one_pow, mul_one]
      nlinarith)

/-- The quantitative estimate specialized to a family with common class parameters. -/
theorem witnessMovingFirstIntegrationQuantitative_of_compactClass
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
    ∃ ε > 0, ∀ (family : K → DressedDispersionSourceFastFamily) (A s₀ bStar : ℝ)
      (hA : 0 < A) (hs : 0 < s₀), 0 < bStar → A * s₀ ≤ ε →
      (∀ w, (family w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
      (∀ w, (family w).s₀.1 = s₀ ∧ (family w).bStar = bStar ∧
        firstStepFamilyMovingSupportConstant (family w).source = A) →
      ∀ (_hdata : ∀ w : K, ∃ C : FirstStepFamilyConstants,
        ∃ P : FirstStepFamilyData
          (DressedSourceParameter (family w).toSmall.s₀.1 (family w).toSmall.bStar) C,
          C.scale = A * s₀ ∧ P.weights = w.val.toLiquidHoneycombWeights ∧
          (∀ z x, P.covariance.kernel z x = dressedSourceFastSpatialMatrixElement (family w) z x) ∧
          (∀ z k, P.externalMultiplier z k = firstStepFamilyPeriodicExternal
            w.val.toLiquidHoneycombWeights firstParametersProfile.toFun (2 * C.scale) k) ∧
          firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c) * Real.sqrt C.scale ≤
            freeDimerPressure w.val.toLiquidHoneycombWeights / 32),
      ∃ cut : K → TorusFirstStepCutoff,
        (∀ w β (ξ : Ξ) T y,
          witnessFirstStepQuantitativeCutoffFamily c (A * s₀) hc (mul_pos hA hs) β ξ T
            w.val.toLiquidHoneycombWeights y = cut w) ∧
        WitnessMovingFirstIntegrationCompactBound D marked K family cut c := by
  obtain ⟨ε, hε, h⟩ :=
    witnessMovingFirstIntegrationQuantitative_of_compactChart D marked hexistence hparity K hK c hc
  refine ⟨ε, hε, ?_⟩
  intro family A s₀ bStar hA hs _ hsmall hchart hfamily _
  have hsupport (w : K) :
      firstStepFamilyMovingSupportConstant (family w).source * (family w).s₀.1 ≤ A * s₀ := by
    rw [(hfamily w).1, (hfamily w).2.2]
  obtain ⟨cut, hcut, _, hbound⟩ := h family s₀ (A * s₀) hs (mul_pos hA hs) hsmall hchart
    (fun w => (hfamily w).1.ge) hsupport
  exact ⟨cut, hcut, hbound⟩

end TiltedIsing.Impl.Transfer
