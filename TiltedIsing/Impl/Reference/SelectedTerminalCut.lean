-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTerminalBirthDiagonal
import TiltedIsing.Impl.Reference.PlaneBirthTerminalMark
import Mathlib.Tactic

/-! # The final chronological cut in the aligned birth readout -/

public section

open Metric
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The final chronological replacement has the half-rate price with the
one-eighth source factor. At lag zero the replacement includes the birth
amplitude. At positive lag it acts on fixed incoming words. -/
theorem selectedPositionPlaneBirthChronological_terminalCut_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d θ Γ cap : ℝ, 0 < d ∧ 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
      ∀ κ ρ B : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 20*Real.sqrt Γ ≤ ρ → 0 ≤ B →
      ∃ C : ℝ, 0 ≤ C ∧
      ∀ i w χ (g : ℂ) (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
        (seed : NativePositionWords base.2) (t n : ℕ), g ∈ ball (0 : ℂ) d →
      let D := packet7C3SelectedChart P i
      let entry k := (nativeStepRatio D g k, nativeDivisor D g (k+1), nativePositionPrescribedContacts D g w (k+1))
      let e h k := if k < h then entry (k+1) else entry k
      let L := nativePositionTrackLabels base
      let U h := nativePositionPlanePrescribedTrack base D 0 seed (e h)
      let a := nativeSourceUnitAtomAmplitude D g
      let Y h := nativePositionPlaneBirthTrackOn L D χ t (U h) (fun k => (e h k).1)
        (if t < h then a (t+1) else a t) n
      let j := t+n
      let labels := (nativePositionPlaneBirthLabelsOn L χ t n).2
      let R := ((2 : ℝ)^j)⁻¹
      let M (m : Fin 2) (width : ℝ) :=
        nativeJetPlaneFamilyMass (m := m.val) (labels.degree m) κ width R R (labels.directions m)
      (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
      (∀ m l q, (labels.directions m l q).length ≤ 2) →
      (∀ m, M m ρ (Y j m) < ⊤) →
      ENNReal.ofReal θ * M 0 ρ (Y j 0) ≤ 1/2 →
      M 1 ρ (Y j 1) ≤ ENNReal.ofReal (B*decay (1/8)^n) →
      ∀ l : NativePositionLocalLabel 1,
      let row k V (τ : NativePositionPlaneMarkedContactIndex labels) :=
        nativePositionPlaneMarkedContactRow labels (nativePositionShellGeometryPAtRatio D j (nativeStepRatio D g k))
          (nativeDivisor D g k) V l τ / a (k+1)
      (∑' τ, ‖row (j+1) (Y (j+1)) τ - row j (Y j) τ‖ₑ) ≤
        ENNReal.ofReal (C*‖g‖*decay (1/8)^n*decay (1/2)^j) := by
  obtain ⟨S₀, hS₀, hSchedule⟩ :=
    selectedPositionPlaneMarkedContactRow_terminalShift_le_of_proposition10 support hsupport hPrinted
  obtain ⟨S₁, hS₁, hDiagonal⟩ :=
    selectedPositionPlaneBirthTrackOn_terminalDiagonalRows_le_of_proposition10 support hsupport hPrinted
  refine ⟨min S₀ S₁, lt_min hS₀ hS₁, ?_⟩
  intro W b s P hs
  obtain ⟨ds, K, θs, Γs, capS, hds, hK, hθs, hΓs, hCapS, hShift⟩ :=
    hSchedule P (hs.trans (min_le_left ..))
  obtain ⟨dd, θd, Γd, capD, hdd, hθd, hΓd, hCapD, hBirth⟩ :=
    hDiagonal P (hs.trans (min_le_right ..))
  let θ := max θs θd
  let Γ := max Γs Γd
  refine ⟨min ds dd, θ, Γ, min capS capD, lt_min hds hdd, hθs.trans_le (le_max_left ..),
    hΓs.trans (le_max_left ..), lt_min hCapS hCapD, ?_⟩
  intro κ ρ B hκ hCap hρ hGram hB
  have hWidth (G : ℝ) (hG : G ≤ Γ) : 20*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hGram
  obtain ⟨Cd, hCd, hAtBirth⟩ := hBirth κ ρ hκ (hCap.trans (min_le_right ..)) hρ (hWidth _ (le_max_right ..))
  let Cs := K*(((24/25*ρ/2)^2)⁻¹)*B
  have hCs : 0 ≤ Cs := by dsimp only [Cs]; positivity
  refine ⟨Cs+Cd.toReal, add_nonneg hCs ENNReal.toReal_nonneg, ?_⟩
  intro i w χ g base seed t n hg D entry e L U a Y j labels R M hz hDirs hFin hSmall hSource l row
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hOrd : U (t+1) t = U t t := by
      apply nativePositionPlanePrescribedTrack_congr_prefix
      intro k hk
      simp only [e, ite_eq_left hk, ite_eq_left (hk.trans (Nat.lt_succ_self _))]
    have hOld : Y t = nativePositionPlaneBirthTrackOn L D χ t (U t) (nativeStepRatio D g) (a t) 0 := by
      simp only [Y, lt_irrefl, ite_false, nativePositionPlaneBirthTrackOn]
      rfl
    have hNew : Y (t+1) = nativePositionPlaneBirthTrackOn L D χ t (U t)
        (nativeStepRatio D g) (a (t+1)) 0 := by
      simp only [Y, Nat.lt_succ_self, ite_true, nativePositionPlaneBirthTrackOn, hOrd]
      rfl
    have hF := hFin 0
    have hS := (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right θs θd)) le_rfl).trans hSmall
    change M 0 ρ (Y t 0) < ⊤ at hF
    change ENNReal.ofReal θd * M 0 ρ (Y t 0) ≤ 1/2 at hS
    rw [hOld] at hF hS
    have hb := hAtBirth i g L χ t (U t) (ball_subset_ball (min_le_right ..) hg) hz hDirs hF hS l
    change (∑' τ, ‖row (t+1) (Y (t+1)) τ - row t (Y t) τ‖ₑ) ≤ _
    rw [hOld, hNew]
    refine hb.trans ?_
    have hConvert : Cd * ENNReal.ofReal (‖g‖*decay (1/2)^t) =
        ENNReal.ofReal (Cd.toReal*(‖g‖*decay (1/2)^t)) := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCd.ne]
    rw [hConvert, ← mul_assoc]
    simp only [Nat.add_zero, pow_zero, mul_one, j]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hCs) (norm_nonneg _)) (pow_nonneg (decay_pos _).le _)
  · have hSame : Y (j+1) = Y j :=
      nativePositionPlaneBirthTrackOn_chronological_terminal_eq base D χ t n seed entry
        (fun k => entry (k+1)) (a t) (a (t+1)) hn
    rw [hSame]
    have hR : 0 < R := by dsimp only [R]; positivity
    have hWin (m : Fin 2) (q) :=
      nativePositionPlane_integral_lt_top_of_mass labels κ ρ R hρ hR m (Y j)
        (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact hFin m) q
    have hMono : M 0 (24/25*ρ) (Y j 0) ≤ M 0 ρ (Y j 0) := by
      have h := nativePositionPlane_smul_familyMass_le labels 0 κ (24/25*ρ) ρ R
        (by positivity) hR 1 (by simpa only [norm_one, Real.sqrt_one, mul_one] using
          (show (24/25 : ℝ)*ρ ≤ ρ by linarith only [hρ])) (Y j)
      simpa only [M, nativeJetPlaneFamilyMass, one_pow, one_smul] using h
    have hGuard : ENNReal.ofReal θs * M 0 (24/25*ρ) (Y j 0) ≤ 1/2 :=
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left θs θd)) hMono).trans hSmall
    have hb := hShift i g j (ball_subset_ball (min_le_left ..) hg) hz κ hκ.le (hCap.trans (min_le_left ..))
      labels (Y j) ρ hρ (hWidth _ (le_max_left ..)) hDirs hWin hGuard l
    refine hb.trans ((mul_le_mul' le_rfl hSource).trans ?_)
    rw [← ENNReal.ofReal_mul (le_of_lt hK |> fun h => mul_nonneg
        (mul_nonneg h (norm_nonneg _)) (pow_nonneg (decay_pos _).le _))]
    rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg hK.le (norm_nonneg _))
      (pow_nonneg (decay_pos _).le _)) (inv_nonneg.mpr (sq_nonneg _)))]
    apply ENNReal.ofReal_le_ofReal
    have he : K*‖g‖*decay (1/2)^j*(((24/25*ρ/2)^2)⁻¹)*(B*decay (1/8)^n) =
        Cs*‖g‖*decay (1/8)^n*decay (1/2)^j := by dsimp only [Cs]; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ENNReal.toReal_nonneg) (norm_nonneg _))
        (pow_nonneg (decay_pos _).le _)) (pow_nonneg (decay_pos _).le _)

end TiltedIsing.Impl.Reference.Packet7R1
