-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingScaledNorm
public import TiltedIsing.Impl.RG.GeneralFamilyIndexedMovingWitness
public import TiltedIsing.Impl.RG.GeneralFamilyPressureCutoff
public import TiltedIsing.Impl.Transfer.WitnessMovingInsertionLastMode
import TiltedIsing.Impl.RG.FirstStepFamilyMovingData
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import Mathlib.Tactic

/-! # The indexed moving witness with the exponent bounded below by `κ √s₀`

Copy of `generalFamilyIndexedMovingWitness_of_externalInputs`
(`TiltedIsing/Impl/RG/GeneralFamilyIndexedMovingWitness.lean`) in which (i) the fast-row exponent
`row √s₀` and mass `Mrow` are hypotheses (the first-step selection supplies them; the original
takes them from an existential statement), (ii) the chart radius is `min 1 (b √d / 2)`, and (iii)
a constant `κMark`, chosen before `d, s₀` and the first-step family (it depends on `γ, row` and the
pressure and exterior constants of `K`), satisfies `κMark √s₀ ≤ a` for the returned witness exponent
whenever `s₀ ≤ 1` and `γ s₀ ≤ d`. This is the indexed marked-radius lower bound (the compatibility step). -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Dimers Grassmann Transfer
open scoped ENNReal FirstSourceGaussianBanach

/-- At the prescribed exterior cutoff and at every member of its moving
chart, the exact witness of the active marked slice has a balanced
representative. The degree and spatial reserves cover the two moment
guards at every positive inner scale bounded by the exterior radius.
§5.6 [`sec:interacting-witnesses`]. -/
theorem generalFamilyIndexedMovingWitness_scaled_of_externalInputs
    (F : Family)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (c : ℝ) (hc : 0 < c) (γ row : ℝ) (hγ : 0 < γ) (hrow : 0 < row) :
    ∃ cap > 0, ∃ κMark > 0, ∀ (d : ℝ) (hd : 0 < d), d ≤ cap →
      ∀ (s₀ : {s : ℝ // 0 < s}) (fast : K → DressedDispersionSourceFastFamily),
      s₀.val ≤ 1 → γ * s₀.val ≤ d →
      (∀ w, (fast w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
      (∀ w, (fast w).s₀ = s₀) →
      (∀ w, firstStepFamilyMovingSupportConstant (fast w).source * s₀.val ≤ d) →
      ∀ Mrow : ℝ, 0 < Mrow →
      (∀ (w : K) (z : DressedSourceParameter (fast w).toSmall.s₀.1 (fast w).toSmall.bStar),
        Summable (fun x => firstIntegrationSpatialWeight (row * Real.sqrt s₀.val) x *
          ‖dressedSourceFastSpatialMatrixElement (fast w) z x‖) ∧
        firstStepPlanarWeightedNorm (row * Real.sqrt s₀.val)
          (dressedSourceFastSpatialMatrixElement (fast w) z) ≤ Mrow) →
      let cut (w : K) := generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights
      ∀ m : CoefficientRgMarkedEnvelopeFamily F.D,
      ∃ a C rate κMax ρMax : ℝ, 0 < a ∧ κMark * Real.sqrt s₀.val ≤ a ∧ 0 < C ∧ 0 < rate ∧
        0 < κMax ∧ 1 ≤ ρMax ∧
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
  let ρ₀ := min 1 (b * Real.sqrt γ / 2)
  have hρ₀ : 0 < ρ₀ := lt_min one_pos (by positivity)
  let κMark := min (min (ρ₀ / 2) row) p / 1024
  have hκMark : 0 < κMark := by dsimp [κMark]; positivity
  refine ⟨min δ (min radius ((c/4)^2)),lt_min hδ (lt_min hradius (by positivity)),κMark,hκMark,?_⟩
  intro d hd hsmall s₀ fast hs1 hγd hchart hscale hsupport Mrow hMrow hrows cut m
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
  have hsqs : Real.sqrt s₀.val ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hs1
  have hsq0 : 0 < Real.sqrt s₀.val := Real.sqrt_pos.mpr s₀.property
  let r := min 1 (b * Real.sqrt d / 2)
  have hr : 0 < r := lt_min one_pos (by positivity)
  obtain ⟨a,C,rate,ha,hC,hrate,hlower,hbound⟩ := indexedMovingWitnessNorm_of_uniformKernels_scaled
    F m hexistence hparity K fast cut d c hd hc hcuts hbare p M b hp hM hb hpress
      (fun w _ => hext w.toLiquidHoneycombWeights) hmargin (row * Real.sqrt s₀.val) Mrow
      (by positivity) hMrow hrows r hr le_rfl
  have hκa : κMark * Real.sqrt s₀.val ≤ a := by
    refine le_trans ?_ hlower
    have hrr : ρ₀ * Real.sqrt s₀.val ≤ r := by
      show ρ₀ * Real.sqrt s₀.val ≤ min 1 (b * Real.sqrt d / 2)
      refine le_min ?_ ?_
      · calc ρ₀ * Real.sqrt s₀.val ≤ 1 * 1 :=
            mul_le_mul (min_le_left _ _) hsqs hsq0.le zero_le_one
          _ = 1 := one_mul 1
      · have hd' : Real.sqrt γ * Real.sqrt s₀.val ≤ Real.sqrt d := by
          rw [← Real.sqrt_mul hγ.le]; exact Real.sqrt_le_sqrt hγd
        calc ρ₀ * Real.sqrt s₀.val ≤ (b * Real.sqrt γ / 2) * Real.sqrt s₀.val :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hsq0.le
          _ = (b / 2) * (Real.sqrt γ * Real.sqrt s₀.val) := by ring
          _ ≤ (b / 2) * Real.sqrt d := mul_le_mul_of_nonneg_left hd' (by positivity)
          _ = b * Real.sqrt d / 2 := by ring
    have h1 : min (min (ρ₀ / 2) row) p * Real.sqrt s₀.val ≤
        min (min (r / 2) (row * Real.sqrt s₀.val)) p := by
      refine le_min (le_min ?_ ?_) ?_
      · calc min (min (ρ₀ / 2) row) p * Real.sqrt s₀.val ≤ (ρ₀ / 2) * Real.sqrt s₀.val :=
            mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hsq0.le
          _ ≤ r / 2 := by linarith [hrr]
      · exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hsq0.le
      · calc min (min (ρ₀ / 2) row) p * Real.sqrt s₀.val ≤ min (min (ρ₀ / 2) row) p * 1 :=
            mul_le_mul_of_nonneg_left hsqs (le_min (le_min (by positivity) hrow.le) hp.le)
          _ ≤ p := by rw [mul_one]; exact min_le_right _ _
    calc κMark * Real.sqrt s₀.val
        = (min (min (ρ₀ / 2) row) p * Real.sqrt s₀.val) / 1024 := by dsimp only [κMark]; ring
      _ ≤ min (min (r / 2) (row * Real.sqrt s₀.val)) p / 1024 := by gcongr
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
  refine ⟨a,C,rate,κMax,ρMax,ha,hκa,hC,hrate,hκMax,hρReserve,?_,?_⟩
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

