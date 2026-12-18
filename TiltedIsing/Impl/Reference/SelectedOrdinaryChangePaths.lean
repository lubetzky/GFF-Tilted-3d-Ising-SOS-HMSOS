-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedMixedBirthMass
public import TiltedIsing.Impl.Reference.PlaneChronologicalOrdinaryPath
import TiltedIsing.Impl.Reference.PlaneOrdinaryBoundaryMemory
import TiltedIsing.Impl.Reference.PlaneAlignedOrdinaryFinite
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import Mathlib.Tactic

/-! # Selected ordinary change paths on the aligned prefixes -/

public section

open Filter Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- One selected seed gives the ordinary path budgets for the boundary and
each chronological replacement. The degree width available before the
replacement pays for its smaller output width. -/
theorem selectedNativeBirthColumns_ordinaryChangePaths_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ θ Γ cap : ℝ, 0 < θ → 0 ≤ Γ → 0 < cap →
      ∃ d κ A M K : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ cap ∧ 0 < A ∧ 20*Real.sqrt (6*Γ) ≤ A ∧
        0 < M ∧ 0 < K ∧
        ENNReal.ofReal (512*Γ/(((24/25 : ℝ)^3*A)^2) * nativePositionPlaneTrimConstant κ) ≤ 1/100 ∧
      ∃ seed : (W.weights × DressedSourceParameter s.val b) → ball (0 : ℂ) d →
        NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
      ∀ i (g : ball (0 : ℂ) d),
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
        let Y h := nativePositionPlanePrescribedTrack common D 0
          (nativePositionPlaneWords_half common.2 (nativePositionSumWords (0 : NativePositionWords base.2) (U 1)))
          (fun k => if k < h then entry (k+1) else entry k)
        let R (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹
        let mass (k : ℕ) (m : Fin 2) (width : ℝ) :=
          nativeJetPlaneFamilyMass (m := m.val) ((L k).2.degree m) κ width (R k) (R k) ((L k).2.directions m)
        let ρ := (24/25 : ℝ)^2*A
        (∀ k, ‖nativeStepRatio D g.val k‖ ≤ 1/201) ∧
        (ENNReal.ofReal θ * (2*ENNReal.ofReal (M*‖g.val‖)) ≤ 1/2 ∧
         320*ENNReal.ofReal (nativePositionPlaneTrimConstant κ)*ENNReal.ofReal θ *
           (2*ENNReal.ofReal (M*‖g.val‖)) ≤ 1/100) ∧
        (∀ k m, mass k m A (X k m) < ⊤ ∧ ∀ h, mass k m A (Y h k m) < ⊤) ∧
        (∀ k, mass k 0 A (X k 0) ≤ ENNReal.ofReal (M*‖g.val‖) ∧
          ∀ h, mass k 0 A (Y h k 0) ≤ ENNReal.ofReal (M*‖g.val‖)) ∧
        (∀ k, mass k 0 ρ (X k 0 - Y 0 k 0) ≤ ENNReal.ofReal (K*‖g.val‖*decay (7/8)^k)) ∧
        (∀ h k, mass k 0 ρ (Y (h+1) k 0 - Y h k 0) ≤
          ENNReal.ofReal (K*‖g.val‖*decay (1/2)^h*decay (7/8)^(k-h))) ∧
        ∀ w t n,
          let B := (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
          let Z := nativePositionPlaneBirthTrack D g.val w t (seed i g) n
          Tendsto (fun L : ℝ => nativeBirthColumn D g.val w L (t+n) t) atTop
            (𝓝 (nativePositionPlaneMarkedTaylorContact B D g.val (t+n) Z
              (nativePositionLocalPairColors (decide (w = 1))) / nativeSourceUnitAtomAmplitude D g.val (t+n+1) -
              if n = 0 then nativeCarry D t g.val else 0)) ∧
          ∀ h (a : ℂ), ‖a‖ ≤ 4/s.val →
            let Q := (nativePositionPlaneBirthLabelsOn L (decide (w = 1)) t n).2
            let V := nativePositionPlaneBirthTrackOn L D (decide (w = 1)) t (Y h)
              (fun k => (if k < h then entry (k+1) else entry k).1) a n
            nativeJetPlaneFamilyMass (Q.degree 1) κ A (R (t+n)) (R (t+n)) (Q.directions 1) (V 1) ≤
              ENNReal.ofReal (decay (1/8))^n * ENNReal.ofReal (A^2*(4/s.val)) := by
  obtain ⟨S₁, hS₁, hRun⟩ :=
    selectedNativeBirthColumns_planeLimit_and_mixedMass_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hChronological⟩ :=
    selectedPositionPlaneChronological_ordinaryPath_le_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs θ Γ cap hθ hΓ hCap
  obtain ⟨dc, θc, Γc, capC, hdc, hθc, hΓc, hCapC, hChron⟩ :=
    hChronological P (hs.trans (min_le_right ..))
  obtain ⟨θb, Γb, capB, hθb, hΓb, hCapB, hBoundary⟩ :=
    selectedPositionPlaneAlignedBoundary_ordinaryDifference_le_of_activity P
  obtain ⟨θf, Γf, capF, hθf, hΓf, hCapF, hFinite⟩ :=
    selectedPositionPlaneAlignedOrdinary_markedMass_lt_top_of_budgets P
  let θ' := max θ (max θc (max θb θf))
  let Γ' := max Γ (max Γc (max Γb Γf))
  have hθ' : 0 < θ' := hθ.trans_le (le_max_left ..)
  have hΓ' : 0 ≤ Γ' := hΓ.trans (le_max_left ..)
  obtain ⟨d₀, κ, A, M, hd₀, hκ, hκcap, hA, hW, hM, hTrim, seed₀, hData⟩ :=
    hRun P (hs.trans (min_le_left ..)) Γ' (min cap (min capC (min capB capF))) hΓ'
      (lt_min hCap (lt_min hCapC (lt_min hCapB hCapF)))
  let ρ := (24/25 : ℝ)^2*A
  let T := nativePositionPlaneTrimConstant κ
  have hT : 0 ≤ T := nativePositionPlaneTrimConstant_nonneg κ
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρA : ρ ≤ A := by dsimp only [ρ]; nlinarith
  have hWidth (G : ℝ) (hG : G ≤ Γ') : 20*Real.sqrt G ≤ A := by
    have h := Real.sqrt_le_sqrt (show G ≤ 6*Γ' by linarith)
    linarith
  have hWidth' (G : ℝ) (hG : G ≤ Γ') : 16*Real.sqrt G ≤ ρ := by
    have h := hWidth G hG
    dsimp only [ρ]
    nlinarith [Real.sqrt_nonneg G]
  have hTrim' (G width : ℝ) (hG : G ≤ Γ') (hw : (24/25 : ℝ)^3*A ≤ width)
      (hG₀ : 0 ≤ G) : ENNReal.ofReal (512*G/width^2*T) ≤ 1/100 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hTrim
    have hw' : 0 < (24/25 : ℝ)^3*A := by positivity
    refine mul_le_mul_of_nonneg_right ?_ hT
    exact div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hw')
      (pow_le_pow_left₀ hw'.le hw 2)
  have hθc' : θc ≤ θ' := (le_max_left ..).trans (le_max_right ..)
  have hθb' : θb ≤ θ' := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hθf' : θf ≤ θ' := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hΓc' : Γc ≤ Γ' := (le_max_left ..).trans (le_max_right ..)
  have hΓb' : Γb ≤ Γ' := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hΓf' : Γf ≤ Γ' := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hκc : κ ≤ capC := hκcap.trans ((min_le_right ..).trans (min_le_left ..))
  have hκb : κ ≤ capB := hκcap.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hκf : κ ≤ capF := hκcap.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  let F := max 4 (64000*T)
  have hF : 0 < F := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left ..)
  let d := min d₀ (min dc (1/(F*θ'*M)))
  have hd : 0 < d := lt_min hd₀ (lt_min hdc (by positivity))
  obtain ⟨Kc, hKc, hChanges⟩ := hChron κ A (M*d) hκ hκc hA (hWidth _ hΓc') (by positivity)
    (hTrim' _ ρ hΓc' (by dsimp only [ρ]; nlinarith) (zero_le_one.trans hΓc))
  let Kb := 2*M*(1+((3/5 : ℝ) + 1/100 + 1/100 + 32*T)/decay (7/8))
  let K := max Kc Kb
  have hK : 0 < K := hKc.trans_le (le_max_left ..)
  let lift (g : ball (0 : ℂ) d) : ball (0 : ℂ) d₀ := ⟨g.val, ball_subset_ball (min_le_left ..) g.property⟩
  refine ⟨d, κ, A, M, K, hd, hκ, hκcap.trans (min_le_left ..), hA, ?_, hM, hK,
    hTrim' _ _ (le_max_left ..) le_rfl hΓ, fun i g => seed₀ i (lift g), ?_⟩
  · exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (le_max_left Γ _) (by norm_num : (0 : ℝ) ≤ 6))) (by norm_num)).trans hW
  intro i g D base cut common L U entry X Y R mass ρ'
  obtain ⟨hU, hY, hBirth⟩ := hData i (lift g)
  have hg : ‖g.val‖ ≤ d := (mem_ball_zero_iff.mp g.property).le
  have hB : θ'*(M*‖g.val‖) ≤ F⁻¹ := by
    calc
      _ ≤ θ'*(M*(1/(F*θ'*M))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hg.trans ((min_le_right ..).trans (min_le_right ..))) hM.le) hθ'.le
      _ = _ := by field_simp
  let E₀ := ENNReal.ofReal (M*‖g.val‖)
  have hAct (c : ℝ) (hc : c ≤ θ') (E : ℝ≥0∞) (hE : E ≤ 2*E₀) :
      ENNReal.ofReal c * E ≤ 1/2 ∧ 320*ENNReal.ofReal T*ENNReal.ofReal c*E ≤ 1/100 := by
    have h : ENNReal.ofReal c * E ≤ ENNReal.ofReal (2*F⁻¹) := by
      refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) hE).trans ?_
      rw [← mul_assoc, mul_comm (ENNReal.ofReal θ'), ← ENNReal.ofReal_ofNat (n := 2)]
      rw [mul_assoc, ← ENNReal.ofReal_mul hθ'.le, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hB (by norm_num))
    constructor
    · refine h.trans ?_
      have hb : 2*F⁻¹ ≤ (1/2 : ℝ) := by
        rw [← div_eq_mul_inv, div_le_iff₀ hF]
        linarith [le_max_left 4 (64000*T)]
      simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hb
    · rw [mul_assoc (320*ENNReal.ofReal T)]
      refine (mul_le_mul' le_rfl h).trans ?_
      rw [← ENNReal.ofReal_ofNat (n := 320), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      have hb : 320*T*(2*F⁻¹) ≤ (1/100 : ℝ) := by
        rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hF]
        linarith [le_max_right 4 (64000*T)]
      simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 100), ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hb
  have hOne (E : ℝ≥0∞) (hE : E ≤ E₀) : E ≤ 2*E₀ :=
    hE.trans (by simpa only [two_mul] using (le_self_add : E₀ ≤ E₀+E₀))
  have hDirs₀ : ∀ m l p, (base.2.directions m l p).length ≤ 2 := fun _ _ _ => Nat.zero_le _
  have hDirs : ∀ m l p, (common.2.directions m l p).length ≤ 2 := by
    intro m l p
    cases l with
    | inl l => exact hDirs₀ m l p
    | inr l => exact nativePositionTrackLabels_directions_length_le_two base hDirs₀ 1 m l p
  have hSeed : nativeJetPlaneFamilyMass (base.2.degree 1) κ A (R 0) (R 0)
      (base.2.directions 1) (U 0 1) < ⊤ := by
    change (∑' l : PEmpty.{1}, _) < ⊤
    simp
  obtain ⟨hX, hXFin, hYFin⟩ := hFinite κ A hκ hκf hA ((hWidth' _ hΓf').trans hρA) i g.val base (seed₀ i (lift g))
    (fun k => (hU k).1) hDirs₀
    (fun k => ⟨((hU k).2).trans_lt ENNReal.ofReal_lt_top, (hAct θf hθf' _ (hOne _ (hU k).2)).1⟩)
    hSeed (fun h k => ⟨(hY h k).trans_lt ENNReal.ofReal_lt_top, (hAct θf hθf' _ (hOne _ (hY h k))).1⟩)
  have hXMass (k : ℕ) : mass k 0 A (X k 0) ≤ E₀ := (hX k 0).trans_le (hU k).2
  have hXFin' (k : ℕ) (m : Fin 2) : mass k m A (X k m) < ⊤ := by
    fin_cases m
    · exact (hXMass k).trans_lt ENNReal.ofReal_lt_top
    · exact hXFin k
  have hYFin' (h k : ℕ) (m : Fin 2) : mass k m A (Y h k m) < ⊤ := by
    fin_cases m
    · exact (hY h k).trans_lt ENNReal.ofReal_lt_top
    · exact hYFin h k
  have hMono {I : Fin 2 → Type} (J : NativePositionWordLabels I) (Q : NativePositionWords J)
      (k : ℕ) (m : Fin 2) :
      nativeJetPlaneFamilyMass (J.degree m) κ ρ (R k) (R k) (J.directions m) (Q m) ≤
        nativeJetPlaneFamilyMass (J.degree m) κ A (R k) (R k) (J.directions m) (Q m) := by
    have hk : 0 < R k := by dsimp [R]; positivity
    have h := nativePositionPlane_smul_familyMass_le J m κ ρ A (R k) hρ.le hk 1
      (by simpa only [norm_one, Real.sqrt_one, mul_one] using hρA) Q
    simpa only [nativeJetPlaneFamilyMass, one_pow, one_smul] using h
  have hPair (k : ℕ) (U V : NativePositionWords (L k).2)
      (hU : mass k 0 A (U 0) ≤ E₀) (hV : mass k 0 A (V 0) ≤ E₀) :
      (∑' l, max
        (nativePositionPlaneLabelMass κ ρ (R k) ((L k).2.directions 0 l) (U 0 l))
        (nativePositionPlaneLabelMass κ ρ (R k) ((L k).2.directions 0 l) (V 0 l))) ≤ 2*E₀ := by
    calc
      _ ≤ mass k 0 ρ (U 0) + mass k 0 ρ (V 0) := by
        simp only [mass, nativeJetPlaneFamilyMass, nativePositionPlaneLabelMass, ← ENNReal.tsum_add]
        exact ENNReal.tsum_le_tsum fun _ => max_le (le_self_add) (le_add_self)
      _ ≤ _ := by
        rw [two_mul]
        exact add_le_add ((hMono _ U k 0).trans hU) ((hMono _ V k 0).trans hV)
  refine ⟨fun k => (hU k).1, hAct θ (le_max_left ..) _ le_rfl, fun k m => ⟨hXFin' k m, fun h => hYFin' h k m⟩,
    fun k => ⟨hXMass k, fun h => hY h k⟩, ?_, ?_, hBirth⟩
  · intro k
    have h := hBoundary κ ρ hκ hκb hρ (hWidth' _ hΓb')
      (hTrim' _ ρ hΓb' (by dsimp only [ρ]; nlinarith) (zero_le_one.trans hΓb)) i g.val base (seed₀ i (lift g))
      (fun k => (hU k).1) hDirs₀ (fun k m =>
        ⟨(hMono _ (X k) k m).trans_lt (hXFin' k m), (hMono _ (Y 0 k) k m).trans_lt (hYFin' 0 k m)⟩)
      (fun k => hAct θb hθb' _ (hPair k (X k) (Y 0 k) (hXMass k) (hY 0 k))) M hM.le
      (fun k _ => (hMono _ (U k) k 0).trans (hU k).2) k
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hr := decay_pos (7/8)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right Kc Kb) (norm_nonneg _)) (pow_nonneg hr.le _)
  · intro h k
    have hg' : ‖g.val‖ < dc := (mem_ball_zero_iff.mp g.property).trans_le
      ((min_le_right ..).trans (min_le_left ..))
    have h' := hChanges i 1 g.val common
      (nativePositionPlaneWords_half common.2 (nativePositionSumWords (0 : NativePositionWords base.2) (U 1)))
      h hg' (fun k => (hU k).1) hDirs hYFin'
      (fun h k => ⟨(hY h k).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hg hM.le)),
        (hAct θc hθc' _ (hOne _ (hY h k))).1⟩)
      (fun k => hAct θc hθc' _ (hPair k (Y (h+1) k) (Y h k) (hY (h+1) k) (hY h k))) k
    refine h'.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left Kc Kb) (norm_nonneg _))
        (pow_nonneg (decay_pos _).le _)) (pow_nonneg (decay_pos _).le _)

end TiltedIsing.Impl.Reference.Packet7R1
