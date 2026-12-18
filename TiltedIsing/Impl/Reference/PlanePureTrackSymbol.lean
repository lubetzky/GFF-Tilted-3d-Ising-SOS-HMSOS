-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneCanonicalPrefixRows
public import TiltedIsing.Impl.Reference.PlaneUntrimmedActivity
public import TiltedIsing.Impl.Reference.PlaneTrackNeutral
import TiltedIsing.Impl.Reference.PlaneLocalTestSize
import TiltedIsing.Impl.Reference.PlanePretrimMassScale
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import Mathlib.Tactic

/-! # The signed canonical symbol of the pure selected plane track -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 GMT20Parameters

private theorem selectedPositionPlaneTrack_neutral_zero_of_mass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ),
      let D := packet7C3SelectedChart P i
      let base := nativePositionOrdinaryTrackSeedLabels
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let U := nativePositionPlaneTrack base D g w 0 (nativePositionPlanePureQuarticSeed D g)
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      ∀ {κ ρ : ℝ}, 0 ≤ κ → κ ≤ κ₀ → 0 < ρ →
        (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
        (∀ j, nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
          ((labels j).directions 0) (U j 0) < ⊤) →
        ∀ j l, PlaneFlavourNeutral D ((labels j).colors 0 l) ∨ U j 0 l = 0 := by
  obtain ⟨κ₀, hκ₀, hMass⟩ := selectedPositionPlaneRetainedSubset_historyMass_of_inputMass P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g w D base labels U R κ ρ hκ hcap hρ hz hU j
  have hbase m l k : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hbase
  induction j with
  | zero => exact nativePositionPlanePureQuarticSeed_neutral D g 0
  | succ j ih =>
    let W₀ : NativePositionWords (labels j) := Fin.cases (U j 0) (fun _ _ => 0)
    have hW : PlaneRowsNeutral D (labels j) W₀ := by
      intro m l
      fin_cases m
      · exact ih l
      · exact Or.inr rfl
    have hr : 0 < R j := by dsimp [R]; positivity
    have hWeight (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) :
        (∫⁻ y, referencePlanar_steinerWeight κ (R j • y) ∂(W₀ m l).variation) < ⊤ := by
      fin_cases m
      · have hf := hU j
        rw [nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant] at hf
        exact nativePositionPlane_integral_lt_top_of_mass (labels j) κ ρ (R j) hρ hr 0 (U j) hf l
      · change (∫⁻ y, referencePlanar_steinerWeight κ (R j • y) ∂(0 : VectorMeasure _ ℂ).variation) < ⊤
        simp
    let _ (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) :
        Nonempty (Fin ((labels j).degree m l) ⊕ Fin m.val) :=
      ⟨.inl ⟨0, (labels j).positive m l⟩⟩
    let hFin (m : Fin 2) (l : (nativePositionTrackLabels base j).1 m) :
        IsFiniteMeasure (W₀ m l).variation := by
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono fun y => referencePlanar_steinerWeight_one_le κ hκ _).trans_lt
        (hWeight m l)
    have hNext := planeRowsNeutral_shellRowsP (labels j) D g w j (hz j) W₀
      (hfin := hFin) hW (by
        intro m r p K _ _
        let _ (v : Fin (r+1)) : IsFiniteMeasure (W₀ _ (p v)).variation := hFin _ (p v)
        exact hMass i g j (hz j) κ hκ hcap K 0 (fun v => (labels j).directions _ (p v))
          (fun v => hDirs j _ (p v)) (fun _ => inferInstance) (fun v => W₀ _ (p v)) _
          (fun v => hWeight _ (p v)))
    have he := nativePositionShellRowsP_zero_congr (labels j) nativePositionLocalWordLabels D g j
      W₀ (U j) (nativePositionPrescribedContacts D g w (j+1)) (fun _ => rfl)
    intro l
    have hh := hNext 0 l
    rw [show nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g j W₀
      (nativePositionPrescribedContacts D g w (j+1)) 0 l =
      nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g j (U j)
        (nativePositionPrescribedContacts D g w (j+1)) 0 l from congrFun he l] at hh
    have hRec : U (j+1) =
        nativePositionShellRowsP (labels j) nativePositionLocalWordLabels D g j (U j)
          (nativePositionPrescribedContacts D g w (j+1)) := by
      simp only [U, nativePositionPlaneTrack, Nat.zero_add]
      rfl
    rw [hRec]
    exact hh

/-- On the prescribed native history, the pure plane track represents the
canonical receiving kernels and their untrimmed integrations, under the
plane activity and canonical shell bounds. The signed kinetic contact is
read on the same pure prefix. -/
theorem selectedPositionPlanePureTrack_kinetic_eq_prefixScalar_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ a : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < a ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ),
      let D := packet7C3SelectedChart P i
      let z := nativeStepRatio D g
      let base := nativePositionOrdinaryTrackSeedLabels
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let U := nativePositionPlaneTrack base D g w 0 (nativePositionPlanePureQuarticSeed D g)
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      let G := sourceRGIntegration D (criticalComplexShells D z true)
      let V := G.flowInput D.shell (packet7C3NativeOrdinaryHistory D g) (JetKernel.zero D.shell.p)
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
        (∀ j, (G.integration j (V j)).ReferenceSymbolPhaseAt .quarterTurn D j ∧
          (G.integration j (V j)).ReferenceSymbolPhaseAt .reflection D j) →
        ∀ j, -(Complex.I * nativePositionShellTaylorContacts (labels j)
          (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP (nativeDivisor D g j)
          1 (U j) 0 (nativePositionKineticLabel true 1)) =
          criticalComplexPrefixScalar D j
            (fun k => packet7C3ComplexQuartic D k.val g, fun k => z k.val) := by
  classical
  obtain ⟨θ₁, Γ₁, κ₁, hθ₁, hΓ₁, hκ₁, hSize⟩ := selectedPositionOrdinaryUntrimmed_sizeData_of_activity P
  obtain ⟨θ₂, Γ₂, κ₂, hθ₂, hΓ₂, hκ₂, hMass⟩ := selectedPositionOrdinaryWickCoefficient_mass_lt_top P
  obtain ⟨κ₃, hκ₃, hNeutral⟩ := selectedPositionPlaneTrack_neutral_zero_of_mass P
  let θ := max θ₁ θ₂
  let Γ := max Γ₁ Γ₂
  let κ₀ := min κ₁ (min κ₂ κ₃)
  let a := 2 * planeRhoFloor support
  have ha : 0 < a := mul_pos (by norm_num) (planeRhoFloor_pos support)
  have ha' : planeRhoFloor support ≤ a := by dsimp [a]; linarith [planeRhoFloor_pos support]
  refine ⟨θ, Γ, κ₀, a, hθ₁.trans_le (le_max_left ..), hΓ₁.trans (le_max_left ..),
    lt_min hκ₁ (lt_min hκ₂ hκ₃), ha, ?_⟩
  intro i g w D z base labels U R sampling G V κ A κK ρK c₁ cΓ hκ hκcap hA
    hΓA hA4 hΓ4 hκK hρK hreserve hz hζ hActivity hShell hInput hOutput hPhase j
  have hbase m l k : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hbase
  have hNeu := hNeutral i g w hκ.le (hκcap.trans ((min_le_right ..).trans (min_le_right ..)))
    hA hz (fun j => (hActivity j).1)
  have hA' : a ≤ A := le_trans (le_add_of_nonneg_right (by positivity)) hΓA
  let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
  let Receive (j : ℕ) := PlaneLeafSymbolInv D ((labels j).degree 0) ((labels j).colors 0)
    ((labels j).directions 0) (U j 0) j c (V j)
  let Read (j : ℕ) := -(Complex.I * nativePositionShellTaylorContacts (labels j)
    (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP (nativeDivisor D g j)
    1 (U j) 0 (nativePositionKineticLabel true 1)) =
    criticalComplexPrefixScalar D j (fun k => packet7C3ComplexQuartic D k.val g, fun k => z k.val)
  have hZero : Receive 0 := nativePositionPlanePureQuarticSeed_flowInput_symbolInv D g G z
  have hStep (j : ℕ) (ih : Receive j) : Receive (j+1) ∧ Read j := by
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
    have hPlaneNeutral (l) : PlaneFlavourNeutral D (col l) ∨ W l = 0 := hNeu j l
    have hFNeutral := nativePositionOrdinaryUntrimmed_neutral_of_historyMass P i g j f col dirs W
      (hz j) hPlaneNeutral (fun m r factor => hHint m r 0 factor)
    obtain ⟨S⟩ := hShell j
    obtain ⟨hExact, hV, hsmall⟩ := hInput j
    have hVNeutral : (V j).ReferenceFlavorNeutral := by
      have hh := nativeOrdinaryHistory_pureFlowInput_eq_curvatureHistory D g j j le_rfl
      change V j = _ at hh
      rw [hh]
      exact (coefficientRgComplexReferenceFlavorNeutral D _ _ j).1 j
    have hInv := planeLeafSymbolInv_untrimmedIntegration_of_sizeData P i g z j f col dirs W
      hdeg heven (V j) S hκK hρK hV hExact hVNeutral ih hP hW rfl (hz j)
      (fun m r => hHint m r 0 1) hPlaneNeutral hreserve hsmall
    have hWmass := hMass i g j (hz j) κ hκ.le
      (hκcap.trans ((min_le_right ..).trans (min_le_left ..))) f col dirs W hpos heven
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
    have hh := planeLeafSymbolInv_nativeOrdinaryHistory_succ_of_untrimmed (labels j) D g w j (U j)
      hκ ha hR hRpos.le (le_max_left ..) hRs hCscale le_rfl hκK hρK
      (hζ j).1 (hζ j).2 hK hKN hTrim hOutDirs hFNeutral hFmass hInv
    refine ⟨?_, ?_⟩
    · simpa only [Receive, labels, U, c, V, G, z, nativePositionTrackLabels,
        nativePositionPlaneTrack, Nat.zero_add] using hh
    · let p := (packet7C3Parameters D).chart (0, 1)
      let T := max R' (momentumNorm (D.A p))
      have hT : 0 ≤ T := hRpos.le.trans (le_max_left ..)
      have hPos (l) : 0 < deg l := by
        cases l with
        | inl l => exact hpos l
        | inr l => exact l.2.val.degree_pos
      have hMoment := (nativeJetPlaneFamilyMass_half_normalize_le deg κ a (R j)
        ha.le hR outDirs F 1 (by norm_num)).trans_lt
          (ENNReal.mul_lt_top (by norm_num) hFmass)
      simp only [inv_one, one_pow, one_smul] at hMoment
      have hBaseSize := planeLabelSizeData_of_planeMass D deg outDirs F hκ.le
        (half_pos ha) (half_pos hR) hPos hOutDirs hMoment.ne
        (R := R') hRpos.le (le_max_left ..) hRs hCscale
      have hTest := PlaneLabelSizeData.of_radius_of_derivativeCap D deg outDirs F
        hRpos hT hBaseSize hOutDirs
      rw [nativeOrdinaryHistory_pureIntegration_eq_prefix D g j] at hInv hK
      have hPhase' := hPhase j
      rw [nativeOrdinaryHistory_pureIntegration_eq_prefix D g j] at hPhase'
      exact nativePositionPureShellTaylorContact_eq_prefixScalar_of_symbolInv D g w j
        hκ (half_pos ha) (half_pos hR) hR hT (le_max_right ..) hInv hFNeutral hMoment
        hTest hκK hρK hK hPhase'.1 hPhase'.2
  have hReceive (k : ℕ) : Receive k := by
    induction k with
    | zero => exact hZero
    | succ k ih => exact (hStep k ih).1
  exact (hStep j (hReceive j)).2

end TiltedIsing.Impl.Reference.Packet7R1
