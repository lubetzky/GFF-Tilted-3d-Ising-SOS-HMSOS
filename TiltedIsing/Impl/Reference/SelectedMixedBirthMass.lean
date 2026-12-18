-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedMixedBirthOrdinaryMass
public import TiltedIsing.Impl.Reference.PlaneBirthTrackOn
import TiltedIsing.Impl.Reference.PlaneMixedBirthSourceBudget
import TiltedIsing.Impl.Reference.PositionPlaneMarkedFinite
import TiltedIsing.Impl.Reference.PlaneShiftOrdinaryExtensions
import TiltedIsing.Impl.Reference.PlaneTrackEmbeddingMass
import TiltedIsing.Impl.Reference.PlanePrescribedTrackRestart
import Mathlib.Tactic

/-! # Uniform mixed birth budgets on the selected member -/

public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The seed identifying the signed native birth readouts also gives the
uniform marked path mass for every chronological cut on the common disc. -/
theorem selectedNativeBirthColumns_planeLimit_and_mixedMass_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (G cap : ℝ), 0 ≤ G → 0 < cap →
      ∃ d κ ρ M : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ cap ∧ 0 < ρ ∧ 20*Real.sqrt (6*G) ≤ ρ ∧ 0 < M ∧
      ENNReal.ofReal (512*G/(((24/25 : ℝ)^3*ρ)^2) * nativePositionPlaneTrimConstant κ) ≤ 1/100 ∧
      ∃ seed : (W.weights × DressedSourceParameter s.val b) → ball (0 : ℂ) d →
        NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
      ∀ i (g : ball (0 : ℂ) d),
        let D := packet7C3SelectedChart P i
        let base := nativePositionOrdinaryTrackSeedLabels
        let R (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹
        let Y := nativePositionPlaneTrack base D g.val 1 0 (seed i g)
        let mass (A : Σ I : Fin 2 → Type, NativePositionWordLabels I) (k : ℕ) (q : Fin 2) :=
          nativeJetPlaneFamilyMass (m := q.val) ((nativePositionTrackLabels A k).2.degree q)
            κ ρ (R k) (R k) ((nativePositionTrackLabels A k).2.directions q)
        let cut := nativePositionTrackLabels base 1
        let common : Σ I : Fin 2 → Type, NativePositionWordLabels I :=
          ⟨_, nativePositionSumWordLabels base.2 cut.2⟩
        let start := nativePositionPlaneWords_half common.2
          (nativePositionSumWords (0 : NativePositionWords base.2) (Y 1))
        let entry (k : ℕ) := (nativeStepRatio D g.val k, nativeDivisor D g.val (k+1),
          nativePositionPrescribedContacts D g.val 1 (k+1))
        let mixed (h : ℕ) := nativePositionPlanePrescribedTrack common D 0 start
          (fun k => if k < h then entry (k+1) else entry k)
        (∀ k, ‖nativeStepRatio D g.val k‖ ≤ 1/201 ∧
          mass base k 0 (Y k 0) ≤ ENNReal.ofReal (M * ‖g.val‖)) ∧
        (∀ h k, mass common k 0 (mixed h k 0) ≤ ENNReal.ofReal (M * ‖g.val‖)) ∧
        ∀ w t n,
          let B := (nativePositionPlaneBirthLabels (decide (w = 1)) t n).2
          let U := nativePositionPlaneBirthTrack D g.val w t (seed i g) n
          let c := nativePositionPlaneMarkedTaylorContact B D g.val (t+n) U
            (nativePositionLocalPairColors (decide (w = 1)))
          Tendsto (fun L : ℝ => nativeBirthColumn D g.val w L (t+n) t) atTop
            (𝓝 (c / nativeSourceUnitAtomAmplitude D g.val (t+n+1) -
              if n = 0 then nativeCarry D t g.val else 0)) ∧
          ∀ h (a : ℂ), ‖a‖ ≤ 4/s.val →
            let L := nativePositionTrackLabels common
            let Z := nativePositionPlaneBirthTrackOn L D (decide (w = 1)) t
              (mixed h) (fun k => (if k < h then entry (k+1) else entry k).1) a
            let G := (nativePositionPlaneBirthLabelsOn L (decide (w = 1)) t n).2
            nativeJetPlaneFamilyMass (G.degree 1) κ ρ (R (t+n)) (R (t+n)) (G.directions 1) (Z n 1) ≤
              ENNReal.ofReal (decay (1/8))^n * ENNReal.ofReal (ρ^2*(4/s.val)) := by
  obtain ⟨S, hS, hRun⟩ := selectedNativeBirthColumns_planeLimit_and_mixedOrdinaryMass_of_proposition10
    support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs G cap hG hcap
  obtain ⟨θ₁, Γ₁, cap₁, hθ₁, hΓ₁, hcap₁, hBudget⟩ :=
    selectedPositionPlaneAlignedMixedBirth_markedMass_le_of_ordinaryActivity P
  obtain ⟨θ₂, Γ₂, cap₂, hθ₂, hΓ₂, hcap₂, hFinite⟩ :=
    selectedPositionPlaneTrack_markedMass_lt_top_of_ordinaryActivity P
  let Γ := max G (max Γ₁ Γ₂)
  let θ := max θ₁ θ₂
  have hθ : 0 < θ := hθ₁.trans_le (le_max_left ..)
  have hΓ : 0 ≤ Γ := hG.trans (le_max_left ..)
  obtain ⟨d₀, κ, ρ, M, hd₀, hκ, hCap, hρ, hWeight, hM, hTrim, seed₀, hNative⟩ :=
    hRun P hs Γ (min cap (min cap₁ cap₂)) hΓ (lt_min hcap (lt_min hcap₁ hcap₂))
  have hWeight' (F : ℝ) (hF : F ≤ Γ) : 16 * Real.sqrt F ≤ ρ := by
    have h := Real.sqrt_le_sqrt (show F ≤ 6*Γ by linarith)
    nlinarith [Real.sqrt_nonneg F, Real.sqrt_nonneg (6*Γ)]
  have hTrim' (F width : ℝ) (hF : F ≤ Γ) (hw : (24/25 : ℝ)^3*ρ ≤ width)
      (hF₀ : 0 ≤ F) :
      ENNReal.ofReal (512*F/width^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hTrim
    have hρ' : 0 < (24/25 : ℝ)^3*ρ := by positivity
    refine mul_le_mul_of_nonneg_right ?_ (nativePositionPlaneTrimConstant_nonneg κ)
    exact div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hρ')
      (pow_le_pow_left₀ hρ'.le hw 2)
  let C : ℝ := max 2 (6400 * nativePositionPlaneTrimConstant κ)
  let d := min d₀ (1/(C*θ*M))
  have hC : 0 < C := (by norm_num : 0 < (2 : ℝ)).trans_le (le_max_left ..)
  have hd : 0 < d := lt_min hd₀ (by positivity)
  let lift (g : ball (0 : ℂ) d) : ball (0 : ℂ) d₀ :=
    ⟨g.val, ball_subset_ball (min_le_left ..) g.property⟩
  refine ⟨d, κ, ρ, M, hd, hκ, hCap.trans (min_le_left ..), hρ, ?_, hM, ?_,
    fun i g => seed₀ i (lift g), ?_⟩
  · exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num : (0 : ℝ) ≤ 6))) (by norm_num)).trans hWeight
  · exact hTrim' G _ (le_max_left ..) le_rfl hG
  intro i g D base R Y mass cut common start entry mixed
  obtain ⟨hY, hMixed, hLim⟩ := hNative i (lift g)
  refine ⟨hY, hMixed, fun w t n => ⟨hLim w t n, ?_⟩⟩
  intro h a ha L0 Z G'
  have hz (k : ℕ) := (hY k).1
  have hBound : θ*(M*‖g.val‖) ≤ C⁻¹ := by
    have hg := (mem_ball_zero_iff.mp g.property).le.trans (min_le_right ..)
    calc
      _ ≤ θ*(M*(1/(C*θ*M))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hg hM.le) hθ.le
      _ = C⁻¹ := by field_simp
  have hAct (p : ℝ) (hp : p ≤ θ) (E : ℝ≥0∞) (hE : E ≤ ENNReal.ofReal (M*‖g.val‖)) :
      ENNReal.ofReal p * E ≤ 1/2 ∧
        64*ENNReal.ofReal (nativePositionPlaneTrimConstant κ)*ENNReal.ofReal p*E ≤ 1/100 := by
    have h : ENNReal.ofReal p * E ≤ ENNReal.ofReal C⁻¹ :=
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hp) hE).trans
        (by rw [← ENNReal.ofReal_mul hθ.le]; exact ENNReal.ofReal_le_ofReal hBound)
    refine ⟨h.trans ?_, ?_⟩
    · have hInv : C⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num : 0 < (2 : ℝ)) (le_max_left 2 _)
      simpa [one_div, ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal hInv
    · rw [mul_assoc]
      refine (mul_le_mul' le_rfl h).trans ?_
      rw [← ENNReal.ofReal_ofNat (n := 64), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64)
          (nativePositionPlaneTrimConstant_nonneg κ))]
      have hR : 64 * nativePositionPlaneTrimConstant κ * C⁻¹ ≤ (1/100 : ℝ) := by
        rw [← div_eq_mul_inv, div_le_iff₀ hC]
        linarith [le_max_right 2 (6400 * nativePositionPlaneTrimConstant κ)]
      simpa [ENNReal.ofReal_div_of_pos] using ENNReal.ofReal_le_ofReal hR
  have hSeedFin : mass base 0 1 (Y 0 1) < ⊤ := by
    change (∑' l : PEmpty.{1}, _) < ⊤
    rw [tsum_empty]
    exact ENNReal.zero_lt_top
  have hNativeFin : ∀ k, mass base k 1 (Y k 1) < ⊤ :=
    hFinite κ hκ (hCap.trans ((min_le_right ..).trans (min_le_right ..))) ρ hρ
      (hWeight' Γ₂ ((le_max_right ..).trans (le_max_right ..))) i g.val 1 base
      (seed₀ i (lift g)) (fun _ _ _ => Nat.zero_le _) hz
      (fun k => ⟨((hY k).2).trans_lt ENNReal.ofReal_lt_top,
        (hAct θ₂ (le_max_right ..) _ (hY k).2).1⟩) hSeedFin
  let startLate := nativePositionSumWords (0 : NativePositionWords base.2) (Y 1)
  let V := nativePositionPlaneTrack common D g.val 1 1 startLate
  have hExt (k : ℕ) : NativePositionWordExtension (Y (k+1)) (V k) := by
    have hRestart := nativePositionPlaneTrack_restart_one base D g.val 1 (seed₀ i (lift g)) k
    have he := (nativePositionPlaneShiftOrdinaryExtensions base D g.val 1 (seed₀ i (lift g)) k).2
    let carrier := Σ A : (Σ I : Fin 2 → Type, NativePositionWordLabels I), NativePositionWords A.2
    let ext (p : carrier) := NativePositionWordExtension p.2 (V k)
    let native (j : ℕ) : carrier := ⟨nativePositionTrackLabels base j, Y j⟩
    have hIndex : native (1+k) = native (k+1) := congrArg native (Nat.add_comm 1 k)
    exact cast (congrArg ext (hRestart.trans hIndex)) he
  have hDirs : ∀ m l p, (common.2.directions m l p).length ≤ 2 := by
    intro m l p
    cases l with
    | inl l => exact Nat.zero_le _
    | inr l =>
      exact nativePositionTrackLabels_directions_length_le_two base
        (fun _ _ _ => Nat.zero_le _) 1 m l p
  have hLate (k : ℕ) (m : Fin 2) := (hExt k).familyMass_eq m κ ρ (R (k+1)) (R (k+1))
  have hFin (k : ℕ) (m : Fin 2) :
      nativeJetPlaneFamilyMass ((nativePositionTrackLabels common k).2.degree m) κ ρ
        (R (k+1)) (R (k+1)) ((nativePositionTrackLabels common k).2.directions m) (V k m) < ⊤ := by
    rw [hLate]
    fin_cases m
    · exact ((hY k.succ).2).trans_lt ENNReal.ofReal_lt_top
    · exact hNativeFin _
  have hSmall (k : ℕ) : nativeJetPlaneFamilyMass ((nativePositionTrackLabels common k).2.degree 0) κ ρ
      (R (k+1)) (R (k+1)) ((nativePositionTrackLabels common k).2.directions 0) (V k 0) ≤
      ENNReal.ofReal (M*‖g.val‖) := by
    rw [hLate]
    exact (hY _).2
  have h := hBudget κ ρ hκ (hCap.trans ((min_le_right ..).trans (min_le_left ..))) hρ
    (hWeight' Γ₁ ((le_max_left ..).trans (le_max_right ..)))
    (hTrim' Γ₁ _ ((le_max_left ..).trans (le_max_right ..)) (by nlinarith) (zero_le_one.trans hΓ₁))
    i g.val common startLate 1 (decide (w = 1)) t h a hz hDirs hFin
    (fun k => hAct θ₁ (le_max_left ..) _ (hSmall k))
    (fun k => ⟨(hMixed h k).trans_lt ENNReal.ofReal_lt_top,
      hAct θ₁ (le_max_left ..) _ (hMixed h k)⟩) n
  refine h.trans (mul_le_mul' le_rfl ?_)
  rw [ENNReal.ofReal_mul (sq_nonneg ρ), ← ofReal_norm]
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ha)

end TiltedIsing.Impl.Reference.Packet7R1
