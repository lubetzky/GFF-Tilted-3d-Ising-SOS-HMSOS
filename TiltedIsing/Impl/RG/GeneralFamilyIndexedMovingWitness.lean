-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GeneralFamilyIndexedMovingWitnessNorm
public import TiltedIsing.Impl.RG.GeneralFamilyPressureCutoff
public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionLastMode
import TiltedIsing.Impl.RG.FirstStepFamilyMovingData
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import Mathlib.Tactic

/-! # The supplied witness on the indexed moving retained algebra -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Dimers Grassmann Transfer
open scoped ENNReal FirstSourceGaussianBanach

/-- The exact moving witness coefficient and its spatial representative at
one torus readout of the indexed family. -/
@[expose] def GeneralFamilyMovingWitnessAt
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (β : ℝ) (hβ : β ∈ (F.D.slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (F.D.slice β).parameterRange)
    (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori)
    (w : LiquidHoneycombWeights) (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (a c C rate : ℝ) : Prop :=
  ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
  ∀ (z : DressedSourceParameter fast.s₀.val fast.bStar)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
    ∃ Qm : WitnessMovingRetainedAlgebra T y fast z,
      HasBalancedMovingInsertionRepresentative cut y fast z a c x Qm
        (C * Real.exp (-rate * max (s : ℝ) ((F.D.slice β).fatSize β))) ∧
      witnessMovingUnnormalizedInsertion (F.D.slice β) β ξ T hT w y fast z Qm =
        witnessInsertionBerezin (F.D.slice β) (m.slice β) β hβ ξ hξ T hT x s hs w y

/-- At the prescribed exterior cutoff and at every member of its moving
chart, the exact witness of the active marked slice has a balanced
representative. The degree and spatial reserves cover the two moment
guards at every positive inner scale bounded by the exterior radius.
§5.6 [`sec:interacting-witnesses`]. -/
theorem generalFamilyIndexedMovingWitness_of_externalInputs
    (F : Family)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (c : ℝ) (hc : 0 < c) :
    ∃ cap > 0, ∀ (d : ℝ) (hd : 0 < d), d ≤ cap →
      ∀ (s₀ : {s : ℝ // 0 < s}) (fast : K → DressedDispersionSourceFastFamily),
      (∀ w, (fast w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
      (∀ w, (fast w).s₀ = s₀) →
      (∀ w, firstStepFamilyMovingSupportConstant (fast w).source * s₀.val ≤ d) →
      let cut (w : K) := generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights
      ∀ m : CoefficientRgMarkedEnvelopeFamily F.D,
      ∃ a C rate κMax ρMax : ℝ, 0 < a ∧ 0 < C ∧ 0 < rate ∧ 0 < κMax ∧ 1 ≤ ρMax ∧
        (∀ (t κ ρ : ℝ), 0 ≤ t → t ≤ d → κ ≤ κMax → ρ ≤ ρMax →
          κ * Real.sqrt t ≤ a/2 ∧ 2*(ρ * Real.sqrt t) ≤ c/2) ∧
        ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
          ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange) (w : K)
            (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
          GeneralFamilyMovingWitnessAt F m β hβ ξ hξ T hT
            w.val.toLiquidHoneycombWeights (cut w) (fast w) a c C rate := by
  obtain ⟨δ,hδ,hδcut⟩ := generalFamilyPressureCutoff_eq_capped_of_smallRadius K hK c hc
  obtain ⟨p,hp,hpress⟩ := witnessFirstStep_freeDimerPressure_lower_uniform K hK
  obtain ⟨M,b,hM,hb,hext⟩ := witnessFirstStep_planarExterior_uniform
    firstParametersProfile.gevrey firstParametersProfile.support
  let L := c * Real.exp 1 * (3 * Real.exp 1 * M)
  have hL : 0 < L := by dsimp [L]; positivity
  let radius := (p / (32 * L))^2
  have hradius : 0 < radius := by dsimp [radius]; positivity
  refine ⟨min δ (min radius ((c/4)^2)),lt_min hδ (lt_min hradius (by positivity)),?_⟩
  intro d hd hsmall s₀ fast hchart hscale hsupport cut m
  have hdδ := hsmall.trans (min_le_left _ _)
  have hmargin : L * Real.sqrt d ≤ p / 32 := by
    have hq : 0 ≤ p / (32 * L) := by positivity
    have h := mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans_eq (Real.sqrt_sq hq)) hL.le
    have he : L * (p / (32 * L)) = p / 32 := by field_simp
    exact h.trans_eq he
  have hw (w : K) : (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights := rfl
  have hprofile (w : K) : (cut w).profile = firstParametersProfile := rfl
  have hcut (w : K) : (cut w).cutoff.d.val = d := (hδcut w d hd hdδ).2
  have hcuts (w : K) : (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cut w).profile = firstParametersProfile ∧ (cut w).cutoff.d.val = d :=
    ⟨hw w,hprofile w,hcut w⟩
  have hbare (w : K) (z : DressedSourceParameter (fast w).s₀.val (fast w).bStar) :
      (sourceFastSetup (fast w) z).mu = kasteleynSymbol w.val.toLiquidHoneycombWeights := by
    funext k
    change (fast w).source.chart.D.μ (physicalPlaneToComplex k) = _
    simpa only [hchart w, kasteleynFamilyChart] using
      kasteleynBareDispersion_plane w.val.toLiquidHoneycombWeights k
  have hmass := witnessMovingFastWeightedMass_uniform K hK fast s₀.val 3 1 s₀.property
    (by norm_num) one_pos (fun w => (congrArg Subtype.val (hscale w).symm).le) hchart (by
      intro w n k
      have hfac : (1 : ℝ) ≤ Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
      exact (lastMode_kasteleynSymbol_iteratedFDeriv_le_three _ n k).trans (by
        simp only [one_pow,mul_one]
        nlinarith))
  obtain ⟨a,C,rate,ha,hC,hr,hbound⟩ := indexedMovingWitnessNorm_of_uniformKernels
    F m hexistence hparity K fast cut d c hd hc hcuts hbare p M b hp hM hb hpress
      (fun w _ => hext w.toLiquidHoneycombWeights) hmargin hmass
  let κMax := (a/2) / Real.sqrt d
  let ρMax := (c/4) / Real.sqrt d
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hκMax : 0 < κMax := div_pos (half_pos ha) hsqrt
  have hρMax : 0 < ρMax := div_pos (by positivity) hsqrt
  have hρReserve : 1 ≤ ρMax := by
    apply (le_div_iff₀ hsqrt).2
    rw [one_mul]
    exact (Real.sqrt_le_sqrt (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq
      (Real.sqrt_sq (by positivity))
  refine ⟨a,C,rate,κMax,ρMax,ha,hC,hr,hκMax,hρReserve,?_,?_⟩
  · intro t κ ρ _ htd hκ hρ
    have hs := Real.sqrt_le_sqrt htd
    constructor
    · calc
        _ ≤ κMax * Real.sqrt d :=
          mul_le_mul hκ hs (Real.sqrt_nonneg _) hκMax.le
        _ = _ := div_mul_cancel₀ _ hsqrt.ne'
    · have h := mul_le_mul hρ hs (Real.sqrt_nonneg _) hρMax.le
      have he : ρMax * Real.sqrt d = c/4 := div_mul_cancel₀ _ hsqrt.ne'
      linarith
  filter_upwards [hbound] with β hβ
  intro D hmem
  obtain ⟨N,hN⟩ := hβ hmem
  refine ⟨N,?_⟩
  intro ξ hξ w T hT hlarge y hy z x s hs
  obtain ⟨n,⟨out⟩⟩ := exists_quotientHexVertex_equiv T
  obtain ⟨hunit,hnorm⟩ := hN ξ hξ T hT hlarge w z y hy n out
  have hsep : 6*(cut w).cutoff.d.val <
      ‖liquidRootPlus w.val.toLiquidHoneycombWeights - liquidRootMinus w.val.toLiquidHoneycombWeights‖ :=
    (witnessFirstStepQuantitativeCutoffFamily_spec c d hc hd β ξ T
      w.val.toLiquidHoneycombWeights y).2.2.2
  have hplateau := witnessMoving_cutoffPlateau_of_supportScale w.val.toLiquidHoneycombWeights
    (fast w) (cut w) (hchart w) (hw w) (hprofile w) hsep
    (by rw [hscale w, hcut w]; exact hsupport w) z
  let V := witnessMovingUnitSpatialKernel D (m.slice β) β hmem ξ hξ T hT x s hs (fast w) z
    (cut w) y c out
  let Qm := ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y
    (1/Real.sqrt (cut w).cutoff.d.val) (Real.sqrt (cut w).cutoff.d.val)
    (witnessMovingRetainedEmbedding T y (sourceFastSetup (fast w) z)) out) V
  refine ⟨Qm,⟨n,out,V,rfl,?_,hnorm x s hs⟩,?_⟩
  · exact witnessMovingUnitSpatialKernel_colourBalanced D (m.slice β) β hmem ξ hξ T hT x s hs
      (fast w) z (cut w) y c out
  · exact witnessMovingUnnormalizedInsertion_eq_witnessBerezin_of_plateau_and_unit
      D (m.slice β) β hmem ξ hξ T hT x s hs (fast w) z (cut w) y hy c hc.ne'
      (by rw [hw w]; exact hbare w z) out hplateau hunit

end TiltedIsing.Impl.RG.Weak51

