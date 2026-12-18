-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlanePureTrackSymbol

public import TiltedIsing.Impl.Reference.PlaneCanonicalGuardedBounds
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.JointStepGuards
import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
public import TiltedIsing.Impl.Reference.PlaneUntrimmedActivity
public import TiltedIsing.Impl.Reference.PlaneTrackNeutral
import all TiltedIsing.Impl.Reference.PlanePureTrackQuartic
import TiltedIsing.Impl.Reference.PlaneLocalTestSize
import TiltedIsing.Impl.Reference.PlanePretrimMassScale
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import Mathlib.Tactic

/-! # The signed scalar of the pure plane track on a guarded prefix -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 GMT20Parameters

/-- The signed pure plane kinetic contact gives the prescribed scalar on
each shell of the guarded prefix. -/
theorem selectedPositionPlanePureTrack_kinetic_eq_prefixScalar_of_prefixActivity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ a : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < a ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (J : ℕ),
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
        (∀ j ≤ J, ‖z j‖ ≤ 1/2) → (∀ j ≤ J, let ζ := nativeDivisor D g (j+1); ζ ≠ 0 ∧ ‖ζ⁻¹‖ ≤ 2) →
        (∀ j ≤ J,
          let E := nativeJetPlaneFamilyMass ((labels j).degree 0) κ A (R j) (R j)
            ((labels j).directions 0) (U j 0)
          E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2) →
        (∀ j ≤ J, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D z true j)) κK
          (infraredScale D.shell j) c₁ cΓ)) →
        (∀ j ≤ J, (V j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) ∧
          (V j).FiniteAt κK ρK (infraredScale D.shell j) ∧
          (c₁ / cΓ) * ((V j).normAt κK ρK (infraredScale D.shell j)).toReal ≤ 1) →
        (∀ j ≤ J,
          let s' := infraredScale D.shell (j+1)
          let K := G.integration j (V j)
          K.FiniteAt κK ρK s' ∧ (K.normalize (nativeDivisor D g (j+1))).FiniteAt κK ρK s' ∧
          ((K.normalize (nativeDivisor D g (j+1))).trim D.shell (j+1)).FiniteAt κK ρK s') →
        (∀ j ≤ J, (G.integration j (V j)).ReferenceSymbolPhaseAt .quarterTurn D j ∧
          (G.integration j (V j)).ReferenceSymbolPhaseAt .reflection D j) →
        ∀ j ≤ J, -(Complex.I * nativePositionShellTaylorContacts (labels j)
          (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP (nativeDivisor D g j)
          1 (U j) 0 (nativePositionKineticLabel true 1)) =
          criticalComplexPrefixScalar D j
            (fun k => packet7C3ComplexQuartic D k.val g, fun k => z k.val) := by
  classical
  obtain ⟨θ₁, Γ₁, κ₁, hθ₁, hΓ₁, hκ₁, hSize⟩ := selectedPositionOrdinaryUntrimmed_sizeData_of_activity P
  obtain ⟨θ₂, Γ₂, κ₂, hθ₂, hΓ₂, hκ₂, hMass⟩ := selectedPositionOrdinaryWickCoefficient_mass_lt_top P
  obtain ⟨κ₃, hκ₃, hNeutral⟩ := selectedPositionPlaneTrack_neutral_zero_of_prefixMass P
  let θ := max θ₁ θ₂
  let Γ := max Γ₁ Γ₂
  let κ₀ := min κ₁ (min κ₂ κ₃)
  let a := 2 * planeRhoFloor support
  have ha : 0 < a := mul_pos (by norm_num) (planeRhoFloor_pos support)
  have ha' : planeRhoFloor support ≤ a := by dsimp [a]; linarith [planeRhoFloor_pos support]
  refine ⟨θ, Γ, κ₀, a, hθ₁.trans_le (le_max_left ..), hΓ₁.trans (le_max_left ..),
    lt_min hκ₁ (lt_min hκ₂ hκ₃), ha, ?_⟩
  intro i g w J D z base labels U R sampling G V κ A κK ρK c₁ cΓ hκ hκcap hA
    hΓA hA4 hΓ4 hκK hρK hreserve hz hζ hActivity hShell hInput hOutput hPhase j hj
  have hbase m l k : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hbase
  have hNeu := hNeutral i g w J hκ.le (hκcap.trans ((min_le_right ..).trans (min_le_right ..)))
    hA hz (fun k hk => (hActivity k hk).1)
  have hA' : a ≤ A := le_trans (le_add_of_nonneg_right (by positivity)) hΓA
  let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
  let Receive (j : ℕ) := PlaneLeafSymbolInv D ((labels j).degree 0) ((labels j).colors 0)
    ((labels j).directions 0) (U j 0) j c (V j)
  let Read (j : ℕ) := -(Complex.I * nativePositionShellTaylorContacts (labels j)
    (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP (nativeDivisor D g j)
    1 (U j) 0 (nativePositionKineticLabel true 1)) =
    criticalComplexPrefixScalar D j (fun k => packet7C3ComplexQuartic D k.val g, fun k => z k.val)
  have hZero : Receive 0 := nativePositionPlanePureQuarticSeed_flowInput_symbolInv D g G z
  have hStep (j : ℕ) (hj : j ≤ J) (ih : Receive j) : Receive (j+1) ∧ Read j := by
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
    have hSize' := hSize i g j (hz j hj) κ hκ.le (hκcap.trans (min_le_left ..))
      f col dirs W hpos heven (hDirs j 0) a A ha'
      (le_trans (by gcongr; exact le_max_left Γ₁ Γ₂) hΓA) hA4
      ((le_max_left Γ₁ Γ₂).trans hΓ4) (hActivity j hj).1
      (le_trans (by gcongr; exact le_max_left θ₁ θ₂) (hActivity j hj).2)
    obtain ⟨hP, hW, hHint⟩ := hSize'
    let _ (l : (nativePositionTrackLabels base j).1 0) : IsFiniteMeasure (W l).variation := hP.1 l
    have hPlaneNeutral (l) : PlaneFlavourNeutral D (col l) ∨ W l = 0 := hNeu j hj l
    have hFNeutral := nativePositionOrdinaryUntrimmed_neutral_of_historyMass P i g j f col dirs W
      (hz j hj) hPlaneNeutral (fun m r factor => hHint m r 0 factor)
    obtain ⟨S⟩ := hShell j hj
    obtain ⟨hExact, hV, hsmall⟩ := hInput j hj
    have hVNeutral : (V j).ReferenceFlavorNeutral := by
      have hh := nativeOrdinaryHistory_pureFlowInput_eq_curvatureHistory D g j j le_rfl
      change V j = _ at hh
      rw [hh]
      exact (coefficientRgComplexReferenceFlavorNeutral D _ _ j).1 j
    have hInv := planeLeafSymbolInv_untrimmedIntegration_of_sizeData P i g z j f col dirs W
      hdeg heven (V j) S hκK hρK hV hExact hVNeutral ih hP hW rfl (hz j hj)
      (fun m r => hHint m r 0 1) hPlaneNeutral hreserve hsmall
    have hWmass := hMass i g j (hz j hj) κ hκ.le
      (hκcap.trans ((min_le_right ..).trans (min_le_left ..))) f col dirs W hpos heven
      (hDirs j 0) a A ha hA (le_trans (by gcongr; exact le_max_right Γ₁ Γ₂) hΓA)
      hA4 ((le_max_right Γ₁ Γ₂).trans hΓ4) (hActivity j hj).1
      (le_trans (by gcongr; exact le_max_right θ₁ θ₂) (hActivity j hj).2)
    have hR : 0 < R j := by dsimp [R]; positivity
    have hCarry : nativeJetPlaneFamilyMass f κ a (R j) (R j) dirs W ≤ E := by
      unfold E nativeJetPlaneFamilyMass
      apply ENNReal.tsum_le_tsum
      intro l
      gcongr
    have hFmass : nativeJetPlaneFamilyMass (m := 0) deg κ a (R j) (R j) outDirs F < ⊤ := by
      unfold nativeJetPlaneFamilyMass
      rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
      exact ENNReal.add_lt_top.mpr ⟨hCarry.trans_lt (hActivity j hj).1, hWmass⟩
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
    obtain ⟨hK, hKN, hTrim⟩ := hOutput j hj
    have hh := planeLeafSymbolInv_nativeOrdinaryHistory_succ_of_untrimmed (labels j) D g w j (U j)
      hκ ha hR hRpos.le (le_max_left ..) hRs hCscale le_rfl hκK hρK
      (hζ j hj).1 (hζ j hj).2 hK hKN hTrim hOutDirs hFNeutral hFmass hInv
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
      have hPhase' := hPhase j hj
      rw [nativeOrdinaryHistory_pureIntegration_eq_prefix D g j] at hPhase'
      exact nativePositionPureShellTaylorContact_eq_prefixScalar_of_symbolInv D g w j
        hκ (half_pos ha) (half_pos hR) hR hT (le_max_right ..) hInv hFNeutral hMoment
        hTest hκK hρK hK hPhase'.1 hPhase'.2
  have hReceive (k : ℕ) (hk : k ≤ J) : Receive k := by
    induction k with
    | zero => exact hZero
    | succ k ih =>
      have hk' : k ≤ J := (Nat.le_succ _).trans hk
      exact (hStep k hk' (ih hk')).1
  exact (hStep j hj (hReceive j hj)).2

/-- The canonical reference scalar on the selected chart is read from the
signed pure plane contact under finite prefix guards. -/
theorem selectedPositionPlanePureTrack_kinetic_eq_prefixScalar_of_finiteGuards
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S ε : ℝ, 0 < S ∧ 0 < ε ∧
      ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∃ θ Γ κ₀ a : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < a ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (J : ℕ),
          let D := packet7C3SelectedChart P i
          let z := nativeStepRatio D g
          let q (k : ℕ) := packet7C3ComplexQuartic D k g
          let base := nativePositionOrdinaryTrackSeedLabels
          let labels (j : ℕ) := (nativePositionTrackLabels base j).2
          let U := nativePositionPlaneTrack base D g w 0 (nativePositionPlanePureQuarticSeed D g)
          let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
          ∀ {κ A : ℝ}, 0 < κ → κ ≤ κ₀ → 0 < A →
          a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
          (∀ j ≤ J, ‖q j‖ ≤ ε) → (∀ j ≤ J+1, ‖z j‖ ≤ 1/201) →
          (∀ j ≤ J,
            let E := nativeJetPlaneFamilyMass ((labels j).degree 0) κ A (R j) (R j)
              ((labels j).directions 0) (U j 0)
            E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2) →
          ∀ j ≤ J, -(Complex.I * nativePositionShellTaylorContacts (labels j)
            (nativePositionShellGeometryP D g j) nativePositionTrimGeometryP (nativeDivisor D g j)
            1 (U j) 0 (nativePositionKineticLabel true 1)) =
            criticalComplexPrefixScalar D j (fun k => q k.val, fun k => z k.val) := by
  obtain ⟨S, m, C, hS, hm, hCalc, hShell⟩ :=
    physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨κK, ρK, εK, hκK, hρK, hεK, hRes, hCan⟩ :=
    nativeOrdinaryHistory_canonicalBounds_of_prefixGuards C.κ_pos C.c₁_pos C.cΓ_pos
  obtain ⟨κP, ρP, εP, hκP, hρP, hεP, hPhase⟩ :=
    criticalComplexCanonicalUnrescaled_referenceSymbolPhases C.κ_pos C.c₁_pos C.cΓ_pos
  let ε := min εK εP
  have hε : 0 < ε := lt_min hεK hεP
  refine ⟨S, ε, hS, hε, ?_⟩
  intro W b s P hs
  obtain ⟨θ, Γ, κ₀, a, hθ, hΓ, hκ₀, ha, hQuartic⟩ :=
    selectedPositionPlanePureTrack_kinetic_eq_prefixScalar_of_prefixActivity P
  refine ⟨θ, Γ, κ₀, a, hθ, hΓ, hκ₀, ha, ?_⟩
  intro i g w J D z q base labels U R κ A hκ hκcap hA hΓA hA4 hΓ4 hq hz hActivity
  have hz' k (hk : k ≤ J+1) : ‖z k‖ ≤ 1/96 := (hz k hk).trans (by norm_num)
  have hCanon j (hj : j ≤ J) :=
    hCan D g j (fun k hk => (hq k (hk.trans hj)).trans (min_le_left ..))
      (fun k hk => hz' k (hk.trans (Nat.succ_le_succ hj)))
      (fun k hk => (hShell W s b P hs i.1 i.2).2 z k
        (hz' k ((hk.trans hj).trans (Nat.le_succ J))))
  have hOut j (hj : j ≤ J) : nativeDivisor D g (j+1) ≠ 0 ∧
      ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 2 := by
    have h := hz (j+1) (Nat.succ_le_succ hj)
    refine ⟨ne_zero_of_norm_sub_one_lt_one ?_,
      (nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) h).trans (by norm_num)⟩
    rw [nativeDivisor_eq_one_add_stepRatio, add_sub_cancel_left]
    exact h.trans_lt (by norm_num)
  have hPhase' j (hj : j ≤ J) :=
    (hPhase D q z j ε hε.le (min_le_right ..) (fun k hk => hq k (hk.trans hj))
      (fun k hk => hz' k ((hk.trans hj).trans (Nat.le_succ J)))
      (fun k hk => (hShell W s b P hs i.1 i.2).2 z k
        (hz' k ((hk.trans hj).trans (Nat.le_succ J))))).2
  refine hQuartic i g w J hκ hκcap hA hΓA hA4 hΓ4 hκK hρK hRes
    (fun j hj => (hz j (hj.trans (Nat.le_succ J))).trans (by norm_num)) hOut hActivity
    (fun j hj => (hCanon j hj).1)
    (fun j hj => ⟨(hCanon j hj).2.1, (hCanon j hj).2.2.1, (hCanon j hj).2.2.2.1⟩)
    (fun j hj => (hCanon j hj).2.2.2.2) ?_
  intro j hj
  rw [nativeOrdinaryHistory_pureIntegration_eq_prefix D g j]
  have he : criticalComplexCanonicalUnrescaled D
      (criticalComplexPureHistory (criticalExtendComplexPrefix (fun k : Fin (j+1) => q k.val)))
      (JetKernel.zero D.shell.p)
      (criticalExtendComplexPrefix (fun k : Fin (j+1) => z k.val)) true j =
    criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory q)
      (JetKernel.zero D.shell.p) z true j := by
    rw [criticalComplexCanonicalUnrescaled_pure_congr_quartics D
      (criticalExtendComplexPrefix (fun k : Fin (j+1) => z k.val)) j
      (l' := q) (fun k hk => by simp [criticalExtendComplexPrefix, Nat.lt_succ_of_le hk])]
    exact criticalComplexCanonicalUnrescaled_congr_prefix D _ (JetKernel.zero D.shell.p) true j
      (fun k hk => by simp [criticalExtendComplexPrefix, Nat.lt_succ_of_le hk])
  rw [he]
  exact hPhase' j hj

end TiltedIsing.Impl.Reference.Packet7R1
