-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepQuantitativeCutoff
public import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastUniform
import TiltedIsing.Impl.RG.FirstStepFamilyMovingData
import TiltedIsing.Impl.Transfer.WitnessMovingCompactCovariance
import TiltedIsing.Impl.Transfer.WitnessMovingMatchedChart
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import Mathlib.Tactic

/-! # The quantitative exterior cutoff at the moving first-step scale -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG
open scoped ENNReal

/-- On a compact weight set, sufficiently small prescribed radii are
unchanged by the geometry and pressure caps of the quantitative selector.
The threshold precedes the choice of weight and torus (the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem witnessFirstStepQuantitativeCutoffFamily_eq_capped_of_smallRadius
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
    ∃ ε > 0, ∀ (w : K) (d : ℝ) (hd : 0 < d), d ≤ ε →
      ∀ {Ξ : Type} (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (y : Fin 3 → ℂ),
        witnessFirstStepQuantitativeCutoffFamily c d hc hd β ξ T w.val.toLiquidHoneycombWeights y =
          witnessFirstStepCappedCutoff w.val.toLiquidHoneycombWeights d hd ∧
        (witnessFirstStepQuantitativeCutoffFamily c d hc hd β ξ T
          w.val.toLiquidHoneycombWeights y).cutoff.d.1 = d := by
  let E := witnessFirstStep_planarExterior_uniform firstParametersProfile.gevrey
    firstParametersProfile.support
  let M := E.choose
  have hM : 0 < M := E.choose_spec.choose_spec.1
  obtain ⟨g, hg, hgeom⟩ := witnessFirstStep_sourceCutoffRadius_lower_uniform K hK
  obtain ⟨p, hp, hpressure⟩ := witnessFirstStep_freeDimerPressure_lower_uniform K hK
  let A := 32 * ((c * Real.exp 1) * (3 * Real.exp 1 * M) + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨min g ((p / A)^2), lt_min hg (pow_pos (div_pos hp hA) _), ?_⟩
  intro w d hd hε Ξ β ξ T y
  let v := w.val.toLiquidHoneycombWeights
  have hgd : d ≤ torusFirstStepSourceCutoffRadius v :=
    (hε.trans (min_le_left _ _)).trans (hgeom w.val w.property)
  have hpd : d ≤ (freeDimerPressure v / A)^2 :=
    (hε.trans (min_le_right _ _)).trans (pow_le_pow_left₀ (div_nonneg hp.le hA.le)
      (div_le_div_of_nonneg_right (hpressure w.val w.property) hA.le) _)
  have he : witnessFirstStepQuantitativeCutoffFamily c d hc hd β ξ T v y =
      witnessFirstStepCappedCutoff v d hd := by
    unfold witnessFirstStepQuantitativeCutoffFamily witnessFirstStepPressureCutoff
    change witnessFirstStepCappedCutoff v (min d ((freeDimerPressure v / A)^2)) _ = _
    simp only [min_eq_left hpd]
  refine ⟨he, ?_⟩
  rw [he, (witnessFirstStepCappedCutoff_spec v d hd).2.2, min_eq_right hgd]

/-- The periodic exterior multiplier is identically one on the moving
cutoff support when the bare support fits the exterior radius. -/
theorem witnessMoving_cutoffPlateau_of_supportScale
    (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily)
    (cut : TorusFirstStepCutoff)
    (hchart : F.source.chart = kasteleynFamilyChart w)
    (hw : cut.cutoff.weights = w) (hp : cut.profile = firstParametersProfile)
    (hsep : 6 * cut.cutoff.d.1 < ‖liquidRootPlus w - liquidRootMinus w‖)
    (hscale : firstStepFamilyMovingSupportConstant F.source * F.s₀.1 ≤ cut.cutoff.d.1)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) (k : ℝ × ℝ)
    (hk : physicalDispersionCutoff (sourceFastSetup F z) k ≠ 0) :
    firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun
      (2 * cut.cutoff.d.1) k = 1 := by
  obtain ⟨t, m, n, hrepr, hsupport⟩ := firstStepFamilyMoving_support_lift F z k hk
  have hplus : Complex.equivRealProd (F.source.chart.p 0) = liquidRootPlus w := by
    simp [hchart, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
  have hminus : Complex.equivRealProd (F.source.chart.p 1) = liquidRootMinus w := by
    simp [hchart, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
  rw [hplus, hminus] at hsupport
  have hd := cut.cutoff.d.property
  have hball := hsupport.imp (fun h => h.trans hscale) (fun h => h.trans hscale)
  have hboundary := cut.externalSupportInsideFourierBoundary
  rw [hw] at hboundary
  rw [hw, hp, hrepr]
  exact firstStepFamilyPeriodicExternal_one_of_lift w
    firstParametersProfile.support firstParametersProfile.plateau (by positivity) hboundary
    (by linarith only [hsep]) t m n (hball.imp (fun h => h.trans (by linarith)) (fun h => h.trans (by linarith)))

/-- A moving fast family whose bare support fits the prescribed radius uses
the same quantitative exterior cutoff for the torus charts and the
moving first-step plateau (the proof of Lemma 5.27 [`lem:moving-first-integration`]; Proposition 5.46 [`prop:witness-first-integration`]).
For a common moving scale `s₀`, the support-radius condition follows
by choosing the common radius `d = A * s₀` for the witnessed support
constant `A`. -/
theorem witnessMovingQuantitativeCutoff_plateau_of_supportScale
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) (c : ℝ) (hc : 0 < c) :
    ∃ ε > 0, ∀ (w : K) (d : ℝ) (hd : 0 < d), d ≤ ε →
      ∀ (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights →
        firstStepFamilyMovingSupportConstant F.source * F.s₀.1 ≤ d →
        ∀ {Ξ : Type} (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (y : Fin 3 → ℂ),
        let cut := witnessFirstStepQuantitativeCutoffFamily c d hc hd β ξ T
          w.val.toLiquidHoneycombWeights y
        cut.cutoff.d.1 = d ∧
        ∀ z k, physicalDispersionCutoff (sourceFastSetup F z) k ≠ 0 →
          firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun
            (2 * cut.cutoff.d.1) k = 1 := by
  obtain ⟨ε, hε, hcut⟩ := witnessFirstStepQuantitativeCutoffFamily_eq_capped_of_smallRadius K hK c hc
  refine ⟨ε, hε, ?_⟩
  intro w d hd hsmall F hchart hscale Ξ β ξ T y cut
  have hr : cut.cutoff.d.1 = d := (hcut w d hd hsmall β ξ T y).2
  obtain ⟨hw, hprofile, _, hsep⟩ :=
    witnessFirstStepQuantitativeCutoffFamily_spec c d hc hd β ξ T w.val.toLiquidHoneycombWeights y
  change cut.cutoff.weights = _ at hw
  change cut.profile = firstParametersProfile at hprofile
  change 6 * cut.cutoff.d.1 < _ at hsep
  exact ⟨hr, witnessMoving_cutoffPlateau_of_supportScale w.val.toLiquidHoneycombWeights
    F cut hchart hw hprofile hsep (hscale.trans_eq hr.symm)⟩

/-- A common positive fast-row interval for the physical moving covariance.
At each weight the selected family can use any witness with the same chart
and scale and with a parameter ball inside the reference ball. The
covariance bound is for the quotient sampled on the actual torus grid
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.27 [`lem:moving-first-integration`], and §5.5.2 [`sec:finite-volume-sources`]). -/
theorem witnessMovingStencilRow_uniform_of_compactChart
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (family : K → DressedDispersionSourceFastFamily) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ w, s ≤ (family w).s₀.1)
    (hchart : ∀ w, (family w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) :
    ∃ r G : ℝ, 0 < r ∧ 0 < G ∧ ∀ (w : K) (F : DressedDispersionSourceFastFamily),
      F.source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights →
      F.s₀.1 = (family w).s₀.1 → F.bStar ≤ (family w).bStar →
      ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
        (T : RGTorusShape) (y : Fin 3 → ℂ) (a : ℝ), 0 ≤ a → a ≤ r →
      ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
        (∑' q, 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) (2 * a)
          (witnessMovingFastQuotient F z y ∘ torusFirstStepModeQuotientEquiv T) x q) ≤
          ENNReal.ofReal G := by
  obtain ⟨b, M, hb, hM, hmass⟩ := witnessMovingFastWeightedMass_uniform K hK family s 3 1 hs
    (by norm_num) one_pos hscale hchart (fun w n k => by
      have hfac : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
      exact (lastMode_kasteleynSymbol_iteratedFDeriv_le_three _ n k).trans
        (by simp only [one_pow, mul_one]; nlinarith))
  refine ⟨b / 2, 24 * Real.exp (b * Real.sqrt 2) * M, by positivity, by positivity, ?_⟩
  intro w F hF hFs hFb z T y a ha har x
  let R := family w
  let u : DressedSourceParameter R.toSmall.s₀.1 R.toSmall.bStar :=
    ⟨z.val, by
      have hz : physicalChartParameterNorm z.val ≤ F.bStar * F.s₀.1 := z.property
      change physicalChartParameterNorm z.val ≤ R.bStar * R.s₀.1
      rw [hFs] at hz
      exact hz.trans (mul_le_mul_of_nonneg_right hFb R.s₀.property.le)⟩
  have hsetup := witnessMoving_sourceFastSetup_eq_of_chart F R z u
    (hF.trans (hchart w).symm) (Subtype.ext hFs) rfl
  have hquot : witnessMovingFastQuotient (T := T) F z y = witnessMovingFastQuotient R u y := by
    funext q
    simp only [witnessMovingFastQuotient, hsetup]
  rw [hquot]
  exact witnessMovingStencilRow_le_of_weightedNorm R b M hb hM
    (fun v T y => witnessMovingFastQuotient_weightedNorm_le_of_planar R b M hb v
      (hmass w v).1 (hmass w v).2 T y) a ha (by linarith) u T y x

end TiltedIsing.Impl.Transfer
