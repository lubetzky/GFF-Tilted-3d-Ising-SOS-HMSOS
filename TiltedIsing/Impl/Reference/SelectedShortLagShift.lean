-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryChangePaths
import TiltedIsing.Impl.Reference.PlaneEarlierMarkReadout
import TiltedIsing.Impl.Reference.PlaneBirthPathMass
import TiltedIsing.Impl.Reference.PlaneBirthTrackGrading
import TiltedIsing.Impl.Reference.PlaneBirthInitialMass
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.PlaneChronologicalCutPropagation
import TiltedIsing.Impl.Reference.SelectedChronologicalInjection
import TiltedIsing.Impl.Reference.SelectedTerminalCut
import TiltedIsing.Impl.Reference.PlaneLagMaskedTelescope
import TiltedIsing.Impl.Reference.SelectedAlignedEndpointRows
import TiltedIsing.Impl.Reference.PlaneTrackEmbeddingMass
import Mathlib.Tactic

/-! # The signed short-lag estimate on the selected disc -/

public section

open Filter Finset Metric MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- On the selected disc, compare the adjacent native birth columns by
summing the chronological signed replacements in the earlier shell units. -/
theorem selectedNativeBirthColumns_shortLagShift_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      let k i (w : ℤˣ) (j t : ℕ) (g : ℂ) :=
        limUnder atTop (fun L : ℝ => nativeBirthColumn (D i) g w L j t)
      ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ i w j l, 5*l < 4*j → ∀ g ∈ ball (0 : ℂ) d,
        ‖k i w (j+1) (j+1-l) g - k i w j (j-l) g‖ ≤ A * ‖g‖ * decay (1/8)^l *
          (decay (5/8)^j + ∑ h ∈ range (j+1), decay (5/8)^(j-h) * decay (1/2)^h) := by
  obtain ⟨S₀, hS₀, hSelect⟩ :=
    selectedNativeBirthColumns_ordinaryChangePaths_of_proposition10 support hsupport hPrinted
  obtain ⟨S₁, hS₁, hEntry⟩ :=
    selectedPositionPlaneBirthChronological_injection_le_of_proposition10 support hsupport hPrinted
  obtain ⟨S₃, hS₃, hTerminal⟩ :=
    selectedPositionPlaneBirthChronological_terminalCut_le_of_proposition10 support hsupport hPrinted
  refine ⟨min S₀ (min S₁ S₃), lt_min hS₀ (lt_min hS₁ hS₃), ?_⟩
  intro W b s P hs D₀ k₀
  have hsSelect := hs.trans (min_le_left ..)
  have hs₁ := hs.trans ((min_le_right ..).trans (min_le_left ..))
  have hs₃ := hs.trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨θp, Γp, capP, hθp, hΓp, hCapP, hPath⟩ :=
    selectedPositionPlaneBirthTrackOn_markedMass_le_sourcePath_of_activity P
  obtain ⟨θr, Γr, capR, hθr, hΓr, hCapR, hRead⟩ :=
    selectedPositionPlaneBirthTrackOn_terminalRows_le_of_earlierOrdinaryChange P
  obtain ⟨θm, Γm, capM, hθm, hΓm, hCapM, hPropagate⟩ :=
    selectedPositionPlaneBirthTrackOn_terminalRows_le_of_chronologicalCut P
  obtain ⟨de, θe, Γe, capE, hde, hθe, hΓe, hCapE, hInject⟩ := hEntry P hs₁
  obtain ⟨df, θf, Γf, capF, hdf, hθf, hΓf, hCapF, hFinish⟩ := hTerminal P hs₃
  obtain ⟨θa, Γa, capA, hθa, hΓa, hCapA, hEndpoints⟩ :=
    selectedPositionPlaneBirthChronological_endpointRows_hasSum P
  let θ := max θp (max θr (max θm (max θe (max θf θa))))
  let Γ := max Γp (max Γr (max Γm (max Γe (max Γf Γa))))
  let cap := min capP (min capR (min capM (min capE (min capF capA))))
  have hθpLe : θp ≤ θ := (le_max_left ..)
  have hθrLe : θr ≤ θ := (le_max_left ..).trans ((le_max_right ..))
  have hθmLe : θm ≤ θ := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..)))
  have hθeLe : θe ≤ θ := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..))))
  have hθfLe : θf ≤ θ := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..)))))
  have hθaLe : θa ≤ θ := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..)))))
  have hΓpLe : Γp ≤ Γ := (le_max_left ..)
  have hΓrLe : Γr ≤ Γ := (le_max_left ..).trans ((le_max_right ..))
  have hΓmLe : Γm ≤ Γ := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..)))
  have hΓeLe : Γe ≤ Γ := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..))))
  have hΓfLe : Γf ≤ Γ := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..)))))
  have hΓaLe : Γa ≤ Γ := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..)))))
  have hcapPLe : cap ≤ capP := (min_le_left ..)
  have hcapRLe : cap ≤ capR := (min_le_right ..).trans ((min_le_left ..))
  have hcapMLe : cap ≤ capM := (min_le_right ..).trans ((min_le_right ..).trans ((min_le_left ..)))
  have hcapELe : cap ≤ capE := (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_left ..))))
  have hcapFLe : cap ≤ capF := (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_left ..)))))
  have hcapALe : cap ≤ capA := (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..)))))
  have hΓ : 0 ≤ Γ := (zero_le_one.trans hΓp).trans hΓpLe
  have hCap : 0 < cap := by dsimp only [cap]; positivity
  obtain ⟨d, κ, A, M, K, hd, hκ, hCapκ, hA, hWidth, hM, hK, hUnary, seed, hData⟩ :=
    hSelect P hsSelect θ Γ cap (hθp.trans_le hθpLe) hΓ hCap
  let ρ := (24/25 : ℝ)^2*A
  let T := nativePositionPlaneTrimConstant κ
  have hT : 0 ≤ T := nativePositionPlaneTrimConstant_nonneg κ
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρA : ρ ≤ A := by dsimp only [ρ]; linarith only [hA]
  have hW (G : ℝ) (hG : G ≤ Γ) : 20*Real.sqrt G ≤ ρ := by
    have h₁ := Real.sqrt_le_sqrt (show 4*G ≤ 6*Γ by linarith only [hG, hΓ])
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at h₁
    dsimp only [ρ]
    linarith only [h₁, hWidth, Real.sqrt_nonneg G]
  have hWp : 16*Real.sqrt Γp ≤ ρ := by linarith only [hW Γp hΓpLe, Real.sqrt_nonneg Γp]
  have hUr (G : ℝ) (hG : G ≤ Γ) :
      ENNReal.ofReal (512*G/(24/25*ρ)^2*T) ≤ 1/100 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hUnary
    have hEq : (24/25 : ℝ)*ρ = (24/25 : ℝ)^3*A := by dsimp only [ρ]; ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num)) (sq_nonneg _)) hT
  obtain ⟨J, hJ, hObserve⟩ := hRead κ ρ hκ (hCapκ.trans hcapRLe) hρ
    (hW _ hΓrLe) (hUr _ hΓrLe)
  let Mₛ := A^2*(4/s.val)
  have hs₀ : 0 < s.val := s.property
  have hMₛ : 0 < Mₛ := by dsimp only [Mₛ]; positivity
  have hW16 (G : ℝ) (hG : G ≤ Γ) : 16*Real.sqrt G ≤ ρ := by
    linarith only [hW G hG, Real.sqrt_nonneg G]
  obtain ⟨Cp, hCp, hLater⟩ := hPropagate κ ρ hκ (hCapκ.trans hcapMLe) hρ (hW _ hΓmLe) (hUr _ hΓmLe)
  obtain ⟨cInject, hCInject, hInjection⟩ := hInject κ A Mₛ hκ (hCapκ.trans hcapELe) hA hMₛ.le
    (hW16 _ hΓeLe) (hUr _ hΓeLe)
  obtain ⟨cFinal, hCFinal, hFinishCut⟩ := hFinish κ ρ Mₛ hκ (hCapκ.trans hcapFLe) hρ (hW _ hΓfLe) hMₛ.le
  let cEarly := J*(2*Mₛ)*K
  let cLater := Cp*(cInject/(decay (1/8)) + (2*Mₛ)*K)/(decay (5/8))
  let C := 1 + cEarly + cLater + cFinal
  have hq : 0 < decay (1/8) := decay_pos _
  have hr : 0 < decay (5/8) := decay_pos _
  have hhalfRate : 0 < decay (1/2) := decay_pos _
  have hOrdRate : 0 < decay (7/8) := decay_pos _
  have hC : 0 < C := by
    dsimp only [C, cEarly, cLater]
    positivity
  let d' := min d (min de df)
  refine ⟨d', C, lt_min hd (lt_min hde hdf), hC, ?_⟩
  intro i w j n hn g₀ hg₀
  let g : ball (0 : ℂ) d := ⟨g₀, ball_subset_ball (min_le_left ..) hg₀⟩
  have hgE : ‖g.val‖ < de := (mem_ball_zero_iff.mp hg₀).trans_le ((min_le_right ..).trans (min_le_left ..))
  have hgF : g.val ∈ ball (0 : ℂ) df := ball_subset_ball
    ((min_le_right ..).trans (min_le_right ..)) hg₀
  let t := j-n
  have hj : t+n = j := by dsimp [t]; omega
  have hj' : t+1+n = j+1 := by omega
  have ht' : t+1 = j+1-n := by dsimp [t]; omega
  let D := packet7C3SelectedChart P i
  let base := nativePositionOrdinaryTrackSeedLabels
  let cut := nativePositionTrackLabels base 1
  let common : Σ I : Fin 2 → Type, NativePositionWordLabels I :=
    ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
  let L := nativePositionTrackLabels common
  let U := nativePositionPlaneTrack base D g.val 1 0 (seed i g)
  let entry k := (nativeStepRatio D g.val k, nativeDivisor D g.val (k+1),
    nativePositionPrescribedContacts D g.val 1 (k+1))
  let X := nativePositionPlanePrescribedTrack common D 0
    (nativePositionSumWords (seed i g) (0 : NativePositionWords cut.2)) entry
  let e h k := if k < h then entry (k+1) else entry k
  let first := nativePositionSumWords (0 : NativePositionWords base.2) (U 1)
  let start := nativePositionPlaneWords_half common.2 first
  let Y h := nativePositionPlanePrescribedTrack common D 0 start (e h)
  let χ := decide (w = 1)
  let a := nativeSourceUnitAtomAmplitude D g.val t
  let B := (nativePositionPlaneBirthLabelsOn L χ t n).2
  let Z := nativePositionPlaneBirthTrackOn L D χ t X (nativeStepRatio D g.val) a n
  let V h := nativePositionPlaneBirthTrackOn L D χ t (Y h) (fun k => (e h k).1) a n
  let localLabel := nativePositionLocalPairColors χ
  let raw (k : ℕ) (F : NativePositionWords B) :=
    nativePositionPlaneMarkedContactRow B (nativePositionShellGeometryPAtRatio D (t+n) (nativeStepRatio D g.val k))
      (nativeDivisor D g.val k) F localLabel
  let rowAt (k : ℕ) (F : NativePositionWords B) (τ : NativePositionPlaneMarkedContactIndex B) :=
    raw k F τ / nativeSourceUnitAtomAmplitude D g.val (k+1)
  let row := rowAt (t+n)
  obtain ⟨hz, hAct, hOrdFin, hOrd, hBoundary, hChange, hBirth⟩ := hData i g
  let R (k : ℕ) : ℝ := ((2 : ℝ)^(t+k))⁻¹
  let Aₗ := nativePositionPlaneBirthLabelsOn L χ t
  let F (k : ℕ) (m : Fin 2) (width : ℝ) :=
    nativeJetPlaneFamilyMass (m := m.val) ((Aₗ k).2.degree m) κ width (R k) (R k) ((Aₗ k).2.directions m)
  let Z₀ := nativePositionPlaneBirthTrackOn L D χ t X (nativeStepRatio D g.val) a
  let V₀ h := nativePositionPlaneBirthTrackOn L D χ t (Y h) (fun k => (e h k).1) a
  have hR (k : ℕ) : 0 < R k := by dsimp [R]; positivity
  have hDirs₀ : ∀ m l p, (base.2.directions m l p).length ≤ 2 := fun _ _ _ => Nat.zero_le _
  have hDirs₁ : ∀ m l p, (common.2.directions m l p).length ≤ 2 := by
    intro m l p
    cases l with
    | inl l => exact hDirs₀ m l p
    | inr l => exact nativePositionTrackLabels_directions_length_le_two base hDirs₀ 1 m l p
  have hDirs := nativePositionPlaneBirthLabelsOn_directions_length_le_two L
    (nativePositionTrackLabels_directions_length_le_two common hDirs₁) χ t
  have hMono (k : ℕ) (m : Fin 2) (Q : NativePositionWords (Aₗ k).2) :
      F k m ρ (Q m) ≤ F k m A (Q m) := by
    have h := nativePositionPlane_smul_familyMass_le (Aₗ k).2 m κ ρ A (R k) hρ.le (hR k) 1
      (by simpa only [norm_one, Real.sqrt_one, mul_one] using hρA) Q
    simpa only [F, nativeJetPlaneFamilyMass, one_pow, one_smul] using h
  let E := ENNReal.ofReal (M*‖g.val‖)
  have hNarrow (k : ℕ) : F k 0 ρ (Z₀ k 0) ≤ E :=
    (hMono k 0 (Z₀ k)).trans ((nativePositionPlaneBirthTrackOn_ordinaryMass L D χ t k X
      (nativeStepRatio D g.val) a κ A (R k)).trans_le (hOrd (t+k)).1)
  have hNarrow' (h k : ℕ) : F k 0 ρ (V₀ h k 0) ≤ E :=
    (hMono k 0 (V₀ h k)).trans ((nativePositionPlaneBirthTrackOn_ordinaryMass L D χ t k
      (Y h) (fun k => (e h k).1) a κ A (R k)).trans_le ((hOrd (t+k)).2 h))
  have hGuard (p : ℝ) (hp : p ≤ θ) (E' : ℝ≥0∞) (hE' : E' ≤ 2*E) :
      ENNReal.ofReal p * E' ≤ 1/2 ∧ 64*ENNReal.ofReal T*ENNReal.ofReal p*E' ≤ 1/100 := by
    have hp' := ENNReal.ofReal_le_ofReal hp
    exact ⟨(mul_le_mul' hp' hE').trans hAct.1,
      (mul_le_mul' (mul_le_mul' (mul_le_mul' (by norm_num) le_rfl) hp') hE').trans hAct.2⟩
  have hAmplitude : ‖a‖ ≤ 4/s.val := selectedNativeSourceUnitAtomAmplitude_norm_le P i g.val t (hz t)
  have hMₛ' : ENNReal.ofReal (ρ^2)*‖a‖ₑ ≤ ENNReal.ofReal Mₛ := by
    dsimp only [Mₛ]
    rw [← ofReal_norm, ENNReal.ofReal_mul (sq_nonneg A)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ.le hρA _))
      (ENNReal.ofReal_le_ofReal hAmplitude)
  let src k := ENNReal.ofReal (decay (1/8))^k * ENNReal.ofReal Mₛ
  have hLeftSource (k : ℕ) : F k 1 ρ (Z₀ k 1) ≤ src k := by
    have h := hPath κ ρ hκ (hCapκ.trans hcapPLe) hρ hWp (hUr _ hΓpLe)
      i g.val L χ t k X a (fun m _ => hz (t+m)) (fun m _ => hDirs m)
      (fun m _ => ⟨(hNarrow m).trans_lt ENNReal.ofReal_lt_top,
        hGuard θp hθpLe _ ((hNarrow m).trans (by rw [two_mul]; exact le_self_add))⟩)
    refine h.trans (mul_le_mul' le_rfl ?_)
    exact (nativePositionPlaneBirthTrackOn_initialMarkedMass L D χ t X (nativeStepRatio D g.val)
      a κ ρ (R 0) (hR 0)).trans_le hMₛ'
  have hRightSource (h k : ℕ) : F k 1 ρ (V₀ h k 1) ≤ src k :=
    (hMono k 1 (V₀ h k)).trans ((hBirth w t k).2 h a hAmplitude)
  have hBoundPair (k : ℕ) (m : Fin 2) (Q Q' : NativePositionWords (Aₗ k).2) (E' : ℝ≥0∞)
      (hQ : F k m ρ (Q m) ≤ E') (hQ' : F k m ρ (Q' m) ≤ E') :
      (∑' l, max (nativePositionPlaneLabelMass κ ρ (R k) ((Aₗ k).2.directions m l) (Q m l))
        (nativePositionPlaneLabelMass κ ρ (R k) ((Aₗ k).2.directions m l) (Q' m l))) ≤ 2*E' := by
    calc
      _ ≤ F k m ρ (Q m) + F k m ρ (Q' m) := by
        simp only [F, nativeJetPlaneFamilyMass, nativePositionPlaneLabelMass, ← ENNReal.tsum_add]
        exact ENNReal.tsum_le_tsum fun _ => max_le le_self_add le_add_self
      _ ≤ _ := by rw [two_mul]; exact add_le_add hQ hQ'
  have hSourcePair (k : ℕ) (Q Q' : NativePositionWords (Aₗ k).2)
      (hQ : F k 1 ρ (Q 1) ≤ src k) (hQ' : F k 1 ρ (Q' 1) ≤ src k) :=
    (hBoundPair k 1 Q Q' (src k) hQ hQ').trans_eq
      (show 2*src k = ENNReal.ofReal ((2*Mₛ)*decay (1/8)^k) by
        dsimp only [src]
        rw [← ENNReal.ofReal_pow (decay_pos _).le,
          ← ENNReal.ofReal_ofNat (n := 2),
          ← ENNReal.ofReal_mul (pow_nonneg (decay_pos (1/8)).le k),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring)
  have hFinite (Q : ∀ k, NativePositionWords (Aₗ k).2)
      (hQ : ∀ k, F k 0 ρ (Q k 0) ≤ E) (hQ' : ∀ k, F k 1 ρ (Q k 1) ≤ src k)
      (k : ℕ) (m : Fin 2) : F k m ρ (Q k m) < ⊤ := by
    fin_cases m
    · exact (hQ k).trans_lt ENNReal.ofReal_lt_top
    · exact (hQ' k).trans_lt (ENNReal.mul_lt_top
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
  have hNative (h k : ℕ) (hh : h ≤ t) : (e h (t+k)).1 = nativeStepRatio D g.val (t+k) := by
    simp only [e, ite_eq_right (show ¬ t+k < h by omega), entry]
  have hEarly :
      (∑' τ, ‖row (V 0) τ - row Z τ‖ₑ) ≤
        ENNReal.ofReal (cEarly*‖g.val‖*decay (1/8)^n*decay (5/8)^(t+n)) ∧
      ∀ h < t, (∑' τ, ‖row (V (h+1)) τ - row (V h) τ‖ₑ) ≤
        ENNReal.ofReal (cEarly*‖g.val‖*decay (1/8)^n*(decay (5/8)^(t+n-h)*decay (1/2)^h)) := by
    as_aux_lemma =>
      constructor
      · have h := hObserve i g.val L χ t 0 n (Nat.zero_le _) (Y 0) X
          (fun k => (e 0 k).1) (nativeStepRatio D g.val) a
          (fun k _ => ⟨hNative _ _ (Nat.zero_le _), rfl, hz (t+k)⟩) (hz _) (hz _)
          (fun k _ => hDirs k)
          (fun k _ m => ⟨hFinite _ (hNarrow' 0) (hRightSource 0) k m, hFinite _ hNarrow hLeftSource k m⟩)
          (fun k _ => hGuard θr hθrLe _
            (hBoundPair k 0 (V₀ 0 k) (Z₀ k) E (hNarrow' 0 k) (hNarrow k))) (K*‖g.val‖) (2*Mₛ)
          (by positivity) (by positivity)
          (fun k _ => by
            refine (nativePositionPlaneBirthTrackOn_ordinaryDifferenceMass L D χ t k (Y 0) X
              (fun k => (e 0 k).1) (nativeStepRatio D g.val) a a κ ρ (R k)).trans_le ?_
            have hSwap : Y 0 (t+k) 0-X (t+k) 0 = -(X (t+k) 0-Y 0 (t+k) 0) := (neg_sub _ _).symm
            rw [hSwap]
            simpa only [nativeJetPlaneFamilyMass, Pi.neg_apply, MeasureTheory.VectorMeasure.variation_neg,
              Nat.sub_zero] using hBoundary (t+k))
          (fun k _ => hSourcePair k _ _ (hRightSource 0 k) (hLeftSource k)) (nativePositionLocalPairColors χ)
        refine h.trans_eq (congrArg ENNReal.ofReal ?_)
        rw [Nat.sub_zero]
        ring
      · intro h ht
        have h' := hObserve i g.val L χ t h n ht.le (Y (h+1)) (Y h)
          (fun k => (e (h+1) k).1) (fun k => (e h k).1) a
          (fun k _ => ⟨hNative _ _ (Nat.succ_le_of_lt ht), hNative _ _ ht.le, hz (t+k)⟩) (hz _) (hz _)
          (fun k _ => hDirs k)
          (fun k _ m => ⟨hFinite _ (hNarrow' (h+1)) (hRightSource (h+1)) k m,
            hFinite _ (hNarrow' h) (hRightSource h) k m⟩)
          (fun k _ => hGuard θr hθrLe _
            (hBoundPair k 0 (V₀ (h+1) k) (V₀ h k) E (hNarrow' (h+1) k) (hNarrow' h k)))
          (K*‖g.val‖*decay (1/2)^h) (2*Mₛ)
          (mul_nonneg (by positivity) (pow_nonneg (decay_pos _).le _)) (by positivity)
          (fun k _ => (nativePositionPlaneBirthTrackOn_ordinaryDifferenceMass L D χ t k
            (Y (h+1)) (Y h) (fun k => (e (h+1) k).1) (fun k => (e h k).1) a a κ ρ (R k)).trans_le
              (hChange h (t+k)))
          (fun k _ => hSourcePair k _ _ (hRightSource (h+1) k) (hRightSource h k))
          (nativePositionLocalPairColors χ)
        exact h'.trans_eq (congrArg ENNReal.ofReal (by ring))

  let a' := nativeSourceUnitAtomAmplitude D g.val (t+1)
  let amp h := if t < h then a' else a
  let Q h := nativePositionPlaneBirthTrackOn L D χ t (Y h) (fun k => (e h k).1) (amp h)
  have hAmp (h : ℕ) : ‖amp h‖ ≤ 4/s.val := by
    dsimp only [amp]
    split
    · exact selectedNativeSourceUnitAtomAmplitude_norm_le P i g.val (t+1) (hz _)
    · exact hAmplitude
  have hOrdWide (h k : ℕ) : F k 0 A (Q h k 0) ≤ E :=
    (nativePositionPlaneBirthTrackOn_ordinaryMass L D χ t k (Y h) (fun k => (e h k).1)
      (amp h) κ A (R k)).trans_le ((hOrd (t+k)).2 h)
  have hOrdN (h k : ℕ) : F k 0 ρ (Q h k 0) ≤ E :=
    (hMono k 0 (Q h k)).trans (hOrdWide h k)
  have hSrcWide (h k : ℕ) : F k 1 A (Q h k 1) ≤ src k := (hBirth w t k).2 h (amp h) (hAmp h)
  have hSrc (h k : ℕ) : F k 1 ρ (Q h k 1) ≤ src k :=
    (hMono k 1 (Q h k)).trans (hSrcWide h k)
  have hFinW (h k : ℕ) (m : Fin 2) : F k m A (Q h k m) < ⊤ := by
    fin_cases m
    · exact (hOrdWide h k).trans_lt ENNReal.ofReal_lt_top
    · exact (hSrcWide h k).trans_lt (ENNReal.mul_lt_top
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
  have hNativeAfter (h k : ℕ) (hh : h ≤ k) : (e h k).1 = nativeStepRatio D g.val k := by
    simp only [e, ite_eq_right (not_lt.mpr hh), entry]
  have hSmall (p : ℝ) (hp : p ≤ θ) (E' : ℝ≥0∞) (hE' : E' ≤ 2*E) :
      ENNReal.ofReal p * E' ≤ 1/2 ∧ 64*ENNReal.ofReal T*ENNReal.ofReal p*E' ≤ 1/100 :=
    hGuard p hp E' hE'
  have hSingle (h k : ℕ) : F k 0 A (Q h k 0) ≤ 2*E :=
    (hOrdWide h k).trans (by rw [two_mul]; exact le_self_add)
  have hEntryFn (h : ℕ) :
      (fun k => (nativeStepRatio D g.val (if k < h then k+1 else k),
        nativeDivisor D g.val ((if k < h then k+1 else k)+1),
        nativePositionPrescribedContacts D g.val 1 ((if k < h then k+1 else k)+1))) = e h := by
    funext k
    by_cases hk : k < h <;> simp only [e, entry, hk, ite_true, ite_false]
  have hRatioFn (h : ℕ) :
      (fun k => nativeStepRatio D g.val (if k < h then k+1 else k)) = (fun k => (e h k).1) :=
    congrArg (fun cal k => (cal k).1) (hEntryFn h)
  have hInjectBound (h : ℕ) (ht : t ≤ h) :
      F (h-t+1) 1 ρ (Q (h+1) (h-t+1) 1 - Q h (h-t+1) 1) ≤
        ENNReal.ofReal (cInject*‖g.val‖*decay (1/2)^h*decay (1/8)^(h-t)) := by
    let Q' (h : ℕ) := nativePositionPlaneBirthTrackOn L D χ t
      (nativePositionPlanePrescribedTrack common D 0 start
        (fun k => (nativeStepRatio D g.val (if k < h then k+1 else k),
          nativeDivisor D g.val ((if k < h then k+1 else k)+1),
          nativePositionPrescribedContacts D g.val 1 ((if k < h then k+1 else k)+1))))
      (fun k => nativeStepRatio D g.val (if k < h then k+1 else k)) (amp h)
    have hEq : Q' = Q := by
      funext q
      dsimp only [Q', Q, Y]
      rw [hEntryFn q, hRatioFn q]
    have h' := hInjection i 1 χ g.val common start t hgE hz hDirs
    change (∀ h k m, F k m A (Q' h k m) < ⊤) →
      (∀ h k, ENNReal.ofReal θe * F k 0 A (Q' h k 0) ≤ 1/2 ∧
        64*ENNReal.ofReal T*ENNReal.ofReal θe * F k 0 A (Q' h k 0) ≤ 1/100) →
      (∀ h k, F k 1 A (Q' h k 1) ≤ src k) →
      ∀ h, t ≤ h → F (h-t+1) 1 ρ (Q' (h+1) (h-t+1) 1 - Q' h (h-t+1) 1) ≤
        ENNReal.ofReal (cInject*‖g.val‖*decay (1/2)^h*decay (1/8)^(h-t)) at h'
    rw [hEq] at h'
    exact h' hFinW (fun h k => hSmall θe hθeLe _ (hSingle h k)) hSrcWide h ht
  have hInterior (h : ℕ) (ht : t ≤ h) (hh : h < t+n) :
      (∑' τ, ‖row (Q (h+1) n) τ - row (Q h n) τ‖ₑ) ≤
        ENNReal.ofReal (cLater*‖g.val‖*decay (1/8)^n*(decay (5/8)^(t+n-h)*decay (1/2)^h)) := by
    let I := cInject*‖g.val‖
    let O := K*‖g.val‖
    have hOrdDiff (k : ℕ) :
        F k 0 ρ (Q (h+1) k 0 - Q h k 0) ≤
          ENNReal.ofReal (O*decay (1/2)^h*decay (7/8)^(t+k-h)) :=
      (nativePositionPlaneBirthTrackOn_ordinaryDifferenceMass L D χ t k (Y (h+1)) (Y h)
        (fun k => (e (h+1) k).1) (fun k => (e h k).1) (amp (h+1)) (amp h) κ ρ (R k)).trans_le
        (hChange h (t+k))
    have h' := hLater i g.val L χ t h n ht hh
      (Y (h+1)) (Y h) (fun k => (e (h+1) k).1) (fun k => (e h k).1) (amp (h+1)) (amp h)
      (fun k hk _ => ⟨hNativeAfter _ _ hk, hNativeAfter _ _ hk.le, hz _⟩)
      (hz _) (hz _) (fun k _ _ => hDirs k)
      (fun k _ _ m => ⟨hFinite _ (hOrdN (h+1)) (hSrc (h+1)) k m, hFinite _ (hOrdN h) (hSrc h) k m⟩)
      (fun k _ _ => hGuard θm hθmLe _
        (hBoundPair k 0 (Q (h+1) k) (Q h k) E (hOrdN (h+1) k) (hOrdN h k)))
      O (2*Mₛ) I (by dsimp [O]; positivity) (by positivity) (by dsimp [I]; positivity) (hInjectBound h ht)
      (fun k _ _ => hOrdDiff k)
      (fun k _ _ => hSourcePair k _ _ (hSrc (h+1) k) (hSrc h k)) localLabel
    refine h'.trans_eq (congrArg ENNReal.ofReal ?_)
    dsimp only [I, O, cLater]
    ring
  have hLast :
      (∑' τ, ‖rowAt (t+n+1) (Q (t+n+1) n) τ - row (Q (t+n) n) τ‖ₑ) ≤
        ENNReal.ofReal (cFinal*‖g.val‖*decay (1/8)^n*decay (1/2)^(t+n)) := by
    have hS : F n 1 ρ (Q (t+n) n 1) ≤ ENNReal.ofReal (Mₛ*decay (1/8)^n) := by
      refine (hSrc (t+n) n).trans_eq ?_
      dsimp only [src]
      rw [← ENNReal.ofReal_pow hq.le, mul_comm, ← ENNReal.ofReal_mul hMₛ.le]
    exact hFinishCut i 1 χ g.val common start t n hgF hz (hDirs n)
      (hFinite _ (hOrdN (t+n)) (hSrc (t+n)) n)
      (hGuard θf hθfLe _ ((hOrdN (t+n) n).trans (by rw [two_mul]; exact le_self_add))).1 hS localLabel
  let mixed h := rowAt (if t+n < h then t+n+1 else t+n) (Q h n)
  have hBegin : mixed 0 = row (V 0) := by
    simp only [mixed, Nat.not_lt_zero, ite_false, row, Q, amp, V]
  have hEarlyEq (h : ℕ) (hh : h ≤ t) : mixed h = row (V h) := by
    simp only [mixed, Q, amp, V, row, ite_eq_right (not_lt.mpr hh),
      ite_eq_right (show ¬ t+n < h by omega)]
  have hNativeX (k : ℕ) : X k = nativePositionPlaneTrack common D g.val 1 0
      (nativePositionSumWords (seed i g) (0 : NativePositionWords cut.2)) k := by
    simpa only [Nat.zero_add] using
      (nativePositionPlanePrescribedTrack_eq_native common D g.val 1 0
        (nativePositionSumWords (seed i g) (0 : NativePositionWords cut.2)) k)
  let baseMass (k : ℕ) (m : Fin 2) :=
    nativeJetPlaneFamilyMass (m := m.val) ((nativePositionTrackLabels base k).2.degree m) κ A
      ((2:ℝ)^k)⁻¹ ((2:ℝ)^k)⁻¹ ((nativePositionTrackLabels base k).2.directions m) (U k m)
  have hBaseMass (k : ℕ) (m : Fin 2) :
      baseMass k m = nativeJetPlaneFamilyMass (m := m.val) ((L k).2.degree m) κ A
        ((2:ℝ)^k)⁻¹ ((2:ℝ)^k)⁻¹ ((L k).2.directions m) (X k m) := by
    have hext := ((nativePositionPlaneShiftOrdinaryExtensions base D g.val 1 (seed i g) k).1).familyMass_eq
      m κ A (((2 : ℝ)^k)⁻¹) (((2 : ℝ)^k)⁻¹)
    rw [← hNativeX k] at hext
    exact hext.symm
  let plane (v : ℕ) := nativePositionPlaneMarkedTaylorContact (nativePositionPlaneBirthLabels χ v n).2
    D g.val (v+n) (nativePositionPlaneBirthTrack D g.val w v (seed i g) n) localLabel /
      nativeSourceUnitAtomAmplitude D g.val (v+n+1) -
      if n = 0 then nativeCarry D v g.val else 0
  let drop (τ : NativePositionPlaneMarkedContactIndex B) := nativePositionPlaneBirthCarryMask n τ
  classical
  have hOrdFin' (k : ℕ) (m : Fin 2) : baseMass k m < ⊤ := by
    rw [hBaseMass]
    exact (hOrdFin k m).1
  have hOrdGuard (k : ℕ) : ENNReal.ofReal θa * baseMass k 0 ≤ 1/2 := by
    have h : baseMass k 0 ≤ E := (hBaseMass k 0).trans_le (hOrd k).1
    exact (hGuard θa hθaLe _ (h.trans (by rw [two_mul]; exact le_self_add))).1
  obtain ⟨hNSigned, hOSigned⟩ := hEndpoints κ A hκ (hCapκ.trans hcapALe) hA
    ((hW _ hΓaLe).trans hρA) i g.val w (seed i g) t n hz hOrdFin' hOrdGuard
  have hNFinal : HasSum (fun τ => if drop τ then 0 else rowAt (t+n+1) (Q (t+n+1) n) τ)
      (plane (t+1)) := by
    simpa only [Q, amp, ite_eq_left (show t < t+n+1 by omega), a', plane, drop, rowAt, raw] using hNSigned
  have hTel (τ : NativePositionPlaneMarkedContactIndex B) :
      rowAt (t+n+1) (Q (t+n+1) n) τ - row Z τ = (mixed 0 τ - row Z τ) +
        ∑ h ∈ range (t+n+1), (mixed (h+1) τ - mixed h τ) := by
    rw [sum_range_sub (fun h => mixed h τ)]
    simp only [mixed, Nat.lt_succ_self, ite_true]
    ring
  have hWiden (c u : ℝ) (hc : c ≤ C) (hu : 0 ≤ u) :
      ENNReal.ofReal (c*‖g.val‖*decay (1/8)^n*u) ≤
        ENNReal.ofReal (C*‖g.val‖*decay (1/8)^n*u) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (pow_nonneg (decay_pos _).le _)) hu)
  have hNonneg₁ : 0 ≤ cEarly := by dsimp only [cEarly]; positivity
  have hNonneg₂ : 0 ≤ cLater := by dsimp only [cLater]; positivity
  have hBoundary' : (∑' τ, ‖mixed 0 τ - row Z τ‖ₑ) ≤
      ENNReal.ofReal (C*‖g.val‖*decay (1/8)^n*decay (5/8)^(t+n)) := by
    rw [hBegin]
    exact hEarly.1.trans (hWiden _ _ (by dsimp only [C]; linarith only [hNonneg₁, hNonneg₂, hCFinal]) (by positivity))
  have hMarked' (h : ℕ) (hh : h ≤ t+n) :
      (∑' τ, ‖mixed (h+1) τ - mixed h τ‖ₑ) ≤
        ENNReal.ofReal (C*‖g.val‖*decay (1/8)^n*(decay (5/8)^(t+n-h)*decay (1/2)^h)) := by
    have hu : 0 ≤ decay (5/8)^(t+n-h)*decay (1/2)^h := by positivity
    rcases lt_or_ge h t with ht | ht
    · rw [hEarlyEq (h+1) ht, hEarlyEq h ht.le]
      exact (hEarly.2 h ht).trans
        (hWiden _ _ (by dsimp only [C]; linarith only [hNonneg₁, hNonneg₂, hCFinal]) hu)
    rcases lt_or_eq_of_le hh with hl | rfl
    · simp only [mixed, ite_eq_right (show ¬ t+n < h+1 by omega), ite_eq_right (not_lt.mpr hh)]
      exact (hInterior h ht hl).trans
        (hWiden _ _ (by dsimp only [C]; linarith only [hNonneg₁, hNonneg₂, hCFinal]) hu)
    · simp only [mixed, Nat.lt_succ_self, ite_true, lt_irrefl, ite_false, row] at hLast ⊢
      exact hLast.trans (by simpa only [Nat.sub_self, pow_zero, one_mul] using
        (hWiden (cFinal) _ (by dsimp only [C]; linarith only [hNonneg₁, hNonneg₂]) hu))
  have hBound := lag_difference_le_of_masked_signed_telescope_enorm (t+n) n drop hNFinal hOSigned
    hTel hC.le (norm_nonneg g.val) hBoundary' hMarked'
  have hLim (v : ℕ) : limUnder atTop (fun L : ℝ => nativeBirthColumn D g.val w L (v+n) v) = plane v :=
    ((hBirth w v n).1).limUnder_eq
  change ‖(limUnder atTop (fun L : ℝ => nativeBirthColumn D g.val w L (j+1) (j+1-n))) -
    (limUnder atTop (fun L : ℝ => nativeBirthColumn D g.val w L j (j-n)))‖ ≤ _
  have hNewLim : limUnder atTop (fun L : ℝ => nativeBirthColumn D g.val w L (j+1) (j+1-n)) =
      plane (t+1) := by
    rw [← ht', ← hj']
    exact hLim (t+1)
  have hOldLim : limUnder atTop (fun L : ℝ => nativeBirthColumn D g.val w L j (j-n)) = plane t := by
    change limUnder atTop (fun L : ℝ => nativeBirthColumn D g.val w L j t) = _
    rw [← hj]
    exact hLim t
  rw [hNewLim, hOldLim, ← hj]
  exact hBound

end TiltedIsing.Impl.Reference.Packet7R1
