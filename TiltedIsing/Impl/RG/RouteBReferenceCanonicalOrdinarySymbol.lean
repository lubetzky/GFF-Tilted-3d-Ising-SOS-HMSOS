-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSeededOrdinarySymbol
public import TiltedIsing.Impl.Reference.W4BulkOneNorm
public import TiltedIsing.Impl.Reference.W4FirstShellRetainedMatching
import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral
import TiltedIsing.Impl.Reference.PlaneUntrimmedActivity
import TiltedIsing.Impl.Reference.PlanePretrimMassScale
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory

/-! # The canonical sampled bulk symbol along the ordinary native track -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- Starting at the sampled UV invariant, the weighted ordinary track
represents the selected sampled bulk symbol at every receiving depth. -/
theorem routeB_selectedOrdinaryTrack_symbol_of_activity_and_bulkBounds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ a : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < a ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      let D := packet7C3SelectedChart P i
      let z := nativeStepRatio D g
      let base := nativePositionOrdinaryTrackSeedLabels
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let U := nativePositionPlaneTrack base D g 1 0 (selectedOrdinaryUVSeedWords P i g)
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      let G := sourceRGIntegration D (criticalComplexShells D z true)
      let V := bulk D (selectedOrdinaryUVEndpoint P i) g
      let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
      ∀ {κ A κK ρK c₁ cΓ : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < A →
        a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
        0 < κK → 0 < ρK → (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρK) ≤ 1 →
        (∀ j, ‖z j‖ ≤ 1/2) → (∀ j, let ζ := nativeDivisor D g (j+1); ζ ≠ 0 ∧ ‖ζ⁻¹‖ ≤ 2) →
        (∀ j,
          let E := nativeJetPlaneFamilyMass ((labels j).degree 0) κ A (R j) (R j)
            ((labels j).directions 0) (U j 0)
          E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2) →
        (∀ j, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D z true j)) κK
          (infraredScale D.shell j) c₁ cΓ)) →
        (∀ j, (V j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) ∧
          (V j).FiniteAt κK ρK (infraredScale D.shell j) ∧
          (c₁ / cΓ) * ((V j).normAt κK ρK (infraredScale D.shell j)).toReal ≤ 1) →
        (∀ j,
          let s' := infraredScale D.shell (j+1)
          let K := G.integration j (V j)
          K.FiniteAt κK ρK s' ∧ (K.normalize (nativeDivisor D g (j+1))).FiniteAt κK ρK s' ∧
          ((K.normalize (nativeDivisor D g (j+1))).trim D.shell (j+1)).FiniteAt κK ρK s') →
        (∀ j l, PlaneFlavourNeutral D ((labels j).colors 0 l) ∨ U j 0 l = 0) →
        PlaneLeafSymbolInv D ((labels 0).degree 0) ((labels 0).colors 0)
          ((labels 0).directions 0) (U 0 0) 0 c (V 0) →
        ∀ j, PlaneLeafSymbolInv D ((labels j).degree 0) ((labels j).colors 0)
          ((labels j).directions 0) (U j 0) j c (V j) := by
  classical
  obtain ⟨θ₁, Γ₁, κ₁, hθ₁, hΓ₁, hκ₁, hSize⟩ := selectedPositionOrdinaryUntrimmed_sizeData_of_activity P
  obtain ⟨θ₂, Γ₂, κ₂, hθ₂, hΓ₂, hκ₂, hMass⟩ := selectedPositionOrdinaryWickCoefficient_mass_lt_top P
  let θ := max θ₁ θ₂
  let Γ := max Γ₁ Γ₂
  let κ₀ := min κ₁ κ₂
  let a := 2 * planeRhoFloor support
  have ha : 0 < a := mul_pos (by norm_num) (planeRhoFloor_pos support)
  have ha' : planeRhoFloor support ≤ a := by dsimp [a]; linarith [planeRhoFloor_pos support]
  refine ⟨θ, Γ, κ₀, a, hθ₁.trans_le (le_max_left ..), hΓ₁.trans (le_max_left ..),
    lt_min hκ₁ hκ₂, ha, ?_⟩
  intro i g D z base labels U R sampling G V c κ A κK ρK c₁ cΓ hκ hκcap hA
    hΓA hA4 hΓ4 hκK hρK hreserve hz hζ hActivity hShell hInput hOutput hNeutral hZero j
  have hbase m l k : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hbase
  have hA' : a ≤ A := le_trans (le_add_of_nonneg_right (by positivity)) hΓA
  let seed := packet7C3SampledOrdinarySeed D (selectedOrdinaryUVEndpoint P i g) (1 + z 0)
  have hFlow (j : ℕ) : V j = @JetKernelIntegration.flowInput (jetF54SamplingKernel D) _
      G D.shell (packet7C3NativeOrdinaryHistory D g) seed j := by
    change bulk D (selectedOrdinaryUVEndpoint P i) g j = _
    rw [bulk_eq_flowInput_reference]
    simp only [JetKernelIntegration.flowInput]
    exact congrArg ((JetKernel.localize D.shell.p (infraredScale D.shell j)
      ((packet7C3NativeOrdinaryHistory D g).localCoefficients j)).add)
      (coefficientRgReferenceSampler_flow D G (packet7C3NativeOrdinaryHistory D g) seed j)
  induction j with
  | zero => exact hZero
  | succ j ih =>
    let f := (labels j).degree 0
    let col := (labels j).colors 0
    let dirs := (labels j).directions 0
    let W := U j 0
    let E := nativeJetPlaneFamilyMass f κ A (R j) (R j) dirs W
    let deg := nativePositionOrdinaryUntrimmedDegree f col
    let outCol := nativePositionOrdinaryUntrimmedColors f col
    let outDirs := nativePositionOrdinaryUntrimmedDirections f col dirs
    let F := nativePositionOrdinaryUntrimmedRows f col D g j dirs W
    let _ : Countable ((nativePositionTrackLabels base j).1 0) := nativePositionOrdinaryTrackLabels_countable j 0
    have hpos := (labels j).positive 0
    have heven := (labels j).even 0
    have hdeg (l) : 2 ≤ f l := by
      obtain ⟨k,hk⟩ := heven l
      have hl := hpos l
      change f l = _ at hk
      change 0 < f l at hl
      omega
    have hSize' := hSize i g j (hz j) κ hκ.le (hκcap.trans (min_le_left ..))
      f col dirs W hpos heven (hDirs j 0) a A ha'
      (le_trans (by gcongr; exact le_max_left Γ₁ Γ₂) hΓA) hA4
      ((le_max_left Γ₁ Γ₂).trans hΓ4) (hActivity j).1
      (le_trans (by gcongr; exact le_max_left θ₁ θ₂) (hActivity j).2)
    obtain ⟨hP, hW, hHint⟩ := hSize'
    let _ (l : (nativePositionTrackLabels base j).1 0) : IsFiniteMeasure (W l).variation := hP.1 l
    have hPlaneNeutral (l) : PlaneFlavourNeutral D (col l) ∨ W l = 0 := hNeutral j l
    have hFNeutral := nativePositionOrdinaryUntrimmed_neutral_of_historyMass P i g j f col dirs W
      (hz j) hPlaneNeutral (fun m r factor => hHint m r 0 factor)
    obtain ⟨S⟩ := hShell j
    obtain ⟨hExact, hV, hsmall⟩ := hInput j
    have hVNeutral : (V j).ReferenceFlavorNeutral :=
      bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i g j
    have hInv := planeLeafSymbolInv_untrimmedIntegration_of_sizeData P i g z j f col dirs W
      hdeg heven (V j) S hκK hρK hV hExact hVNeutral ih hP hW rfl (hz j)
      (fun m r => hHint m r 0 1) hPlaneNeutral hreserve hsmall
    have hWmass := hMass i g j (hz j) κ hκ.le
      (hκcap.trans (min_le_right ..)) f col dirs W hpos heven
      (hDirs j 0) a A ha hA (le_trans (by gcongr; exact le_max_right Γ₁ Γ₂) hΓA)
      hA4 ((le_max_right Γ₁ Γ₂).trans hΓ4) (hActivity j).1
      (le_trans (by gcongr; exact le_max_right θ₁ θ₂) (hActivity j).2)
    have hR : 0 < R j := by dsimp [R]; positivity
    have hCarry : nativeJetPlaneFamilyMass f κ a (R j) (R j) dirs W ≤ E := by
      unfold E nativeJetPlaneFamilyMass
      apply ENNReal.tsum_le_tsum
      intro l
      gcongr
    have hFmass : nativeJetPlaneFamilyMass (m := 0) deg κ a (R j) (R j) outDirs F < ⊤ := by
      unfold nativeJetPlaneFamilyMass
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
      exact ENNReal.add_lt_top.mpr ⟨hCarry.trans_lt (hActivity j).1, hWmass⟩
    have hOutDirs (l) (k : Fin (deg l)) : (outDirs l k).length ≤ 2 := by
      cases l with
      | inl l => exact hDirs j 0 l k
      | inr l =>
        let p := l.2.val.pick (.inr (.inr k))
        exact hDirs j 0 (l.1.2 p.1) p.2
    let R' := 2 * infraredScale D.shell (j+1)
    let Cscale := max 1 (planeSlotConst D * (2 * D.shell.dStar.val))
    have hRs : planeSlotConst D * R' ≤ Cscale * (R j/2) := by
      calc
        _ = (planeSlotConst D * (2 * D.shell.dStar.val)) * (R j/2) := by
          unfold R' R infraredScale
          rw [pow_succ]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (half_pos hR).le
    have hCscale : Cscale^2 ≤ a/2 := by
      apply planeSlotConst_selected_sq_le P i
      dsimp [a]
      linarith
    have hRpos : 0 < R' := mul_pos zero_lt_two
      (div_pos D.shell.dStar.property (by positivity))
    obtain ⟨hK, hKN, hTrim⟩ := hOutput j
    have hKNeutral : (G.integration j (V j)).ReferenceFlavorNeutral :=
      sourceRGGaussianStep_referenceFlavorNeutral D (criticalComplexShells D z true) j hVNeutral
    rw [hFlow (j+1)]
    rw [hFlow j] at hK hKN hTrim hInv hKNeutral
    have hh := routeB_planeLeafSymbolInv_seededOrdinaryHistory_succ_of_untrimmed (labels j) D g 1 j
      (U j) seed hκ ha hR hRpos.le (le_max_left ..) hRs hCscale le_rfl hκK hρK
      hKNeutral (hζ j).1 (hζ j).2 hK hKN hTrim hOutDirs hFNeutral hFmass hInv
    simpa only [labels, U, c, G, z, nativePositionTrackLabels,
      nativePositionPlaneTrack, Nat.zero_add] using hh

end TiltedIsing.Impl.Reference.Packet7R1
