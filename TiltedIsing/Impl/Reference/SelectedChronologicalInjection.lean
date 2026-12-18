-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthChronologicalAmplitude
import Mathlib.Tactic

/-! # Uniform injection at and after a marked birth -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The chronological replacement at any cut at or after the birth injects
the half-rate change times the incoming one-eighth source path. -/
theorem selectedPositionPlaneBirthChronological_injection_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d θ Γ cap : ℝ, 0 < d ∧ 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
      ∀ κ A B : ℝ, 0 < κ → κ ≤ cap → 0 < A → 0 ≤ B →
      let ρ := (24/25 : ℝ)^2*A
      16*Real.sqrt Γ ≤ ρ →
      ENNReal.ofReal (512*Γ/(24/25*ρ)^2*nativePositionPlaneTrimConstant κ) ≤ 1/100 →
      ∃ C : ℝ, 0 ≤ C ∧
      ∀ i w χ (g : ℂ) (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
        (seed : NativePositionWords base.2) (t : ℕ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let e h k := if k < h then k+1 else k
      let L := nativePositionTrackLabels base
      let U h := nativePositionPlanePrescribedTrack base D 0 seed
        (fun k => (nativeStepRatio D g (e h k), nativeDivisor D g (e h k+1),
          nativePositionPrescribedContacts D g w (e h k+1)))
      let z h k := nativeStepRatio D g (e h k)
      let a := nativeSourceUnitAtomAmplitude D g
      let Y h := nativePositionPlaneBirthTrackOn L D χ t (U h) (z h) (if t < h then a (t+1) else a t)
      let labels k := (nativePositionPlaneBirthLabelsOn L χ t k).2
      let R (k : ℕ) := ((2 : ℝ)^(t+k))⁻¹
      let M (k : ℕ) (m : Fin 2) (width : ℝ) :=
        nativeJetPlaneFamilyMass (m := m.val) ((labels k).degree m) κ width (R k) (R k) ((labels k).directions m)
      (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
      (∀ k m l q, ((labels k).directions m l q).length ≤ 2) →
      (∀ h k m, M k m A (Y h k m) < ⊤) →
      (∀ h k, ENNReal.ofReal θ * M k 0 A (Y h k 0) ≤ 1/2 ∧
        64*ENNReal.ofReal (nativePositionPlaneTrimConstant κ)*ENNReal.ofReal θ * M k 0 A (Y h k 0) ≤ 1/100) →
      (∀ h k, M k 1 A (Y h k 1) ≤ ENNReal.ofReal (decay (1/8))^k * ENNReal.ofReal B) →
      ∀ h, t ≤ h →
      M (h-t+1) 1 ρ (Y (h+1) (h-t+1) 1 - Y h (h-t+1) 1) ≤
        ENNReal.ofReal (C*‖g‖*decay (1/2)^h*decay (1/8)^(h-t)) := by
  obtain ⟨S₀, hS₀, hLater⟩ :=
    selectedPositionPlaneBirthChronological_markedInjection_le_of_proposition10 support hsupport hPrinted
  obtain ⟨S₁, hS₁, hBirth⟩ :=
    selectedPositionPlaneBirthChronological_initialInjection_le_of_proposition10 support hsupport hPrinted
  refine ⟨min S₀ S₁, lt_min hS₀ hS₁, ?_⟩
  intro W b s P hs
  obtain ⟨de, Ce, θe, Γe, capE, hde, hCe, hθe, hΓe, hCapE, hInject⟩ :=
    hLater P (hs.trans (min_le_left ..))
  obtain ⟨di, θi, Γi, capI, hdi, hθi, hΓi, hCapI, hInitial⟩ :=
    hBirth P (hs.trans (min_le_right ..))
  let θ := max θe θi
  let Γ := max Γe Γi
  refine ⟨min de di, θ, Γ, min capE capI, lt_min hde hdi, hθe.trans_le (le_max_left ..),
    hΓe.trans (le_max_left ..), lt_min hCapE hCapI, ?_⟩
  intro κ A B hκ hCap hA hB ρ hGram hUnary
  let T := nativePositionPlaneTrimConstant κ
  have hT := nativePositionPlaneTrimConstant_nonneg κ
  have hWidth (G : ℝ) (hG : G ≤ Γ) : 16*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hGram
  have hUnary' : ENNReal.ofReal (512*Γi/(24/25*ρ)^2*T) ≤ 1/100 :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right Γe Γi) (by norm_num))
        (sq_nonneg _)) hT)).trans hUnary
  obtain ⟨Ci, hCi, hAtBirth⟩ := hInitial κ A hκ (hCap.trans (min_le_right ..)) hA
    (hWidth _ (le_max_right ..)) hUnary'
  let X (width : ℝ) := ENNReal.ofReal (512*Γe/width^2*T)
  let F := 8*X (24/25*A) + 832*ENNReal.ofReal T +
    51*((3/5 : ℝ≥0∞) + X (24/25*ρ) + 96*ENNReal.ofReal T)
  let Ce' : ℝ≥0∞ := F * (ENNReal.ofReal Ce * ENNReal.ofReal B)
  have hCe' : Ce' < ⊤ := by dsimp only [Ce', F, X]; finiteness
  let C := max Ci.toReal Ce'.toReal
  refine ⟨C, ENNReal.toReal_nonneg.trans (le_max_left ..), ?_⟩
  intro i w χ g base seed t hg D e L U z a Y labels R M hz hDirs hFin hAct hSource h hh
  have hGuard (p : ℝ) (hp : p ≤ θ) (cut k : ℕ) :
      ENNReal.ofReal p * M k 0 A (Y cut k 0) ≤ 1/2 ∧
        64*ENNReal.ofReal T*ENNReal.ofReal p * M k 0 A (Y cut k 0) ≤ 1/100 := by
    have h' := ENNReal.ofReal_le_ofReal hp
    exact ⟨(mul_le_mul' h' le_rfl).trans (hAct cut k).1,
      (mul_le_mul' (mul_le_mul' le_rfl h') le_rfl).trans (hAct cut k).2⟩
  rcases eq_or_lt_of_le hh with rfl | hlt
  · have h := hAtBirth i w χ g base seed t (hg.trans_le (min_le_right ..))
    have hOld : (if t < t then a (t+1) else a t) = a t := ite_eq_right (lt_irrefl _)
    have hNew : (if t < t+1 then a (t+1) else a t) = a (t+1) := ite_eq_left (Nat.lt_succ_self _)
    have hFin' := hFin t 0 0
    have hAct' := hGuard θi (le_max_right ..) t 0
    simp only [Y, hOld] at hFin' hAct'
    have hb := h hz (hDirs 0) hFin' hAct'.1 hAct'.2
    have h₁ (k : ℕ) (hk : k = 1) :
        M k 1 ρ (Y (t+1) k 1 - Y t k 1) ≤ Ci * ENNReal.ofReal (‖g‖*decay (1/2)^t) := by
      subst k
      simpa only [Y, hOld, hNew] using hb
    refine (h₁ (t-t+1) (by omega)).trans ?_
    rw [Nat.sub_self, pow_zero, mul_one]
    rw [← ENNReal.ofReal_toReal hCi.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = Ci.toReal*‖g‖*decay (1/2)^t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)) (pow_nonneg (decay_pos _).le _)
  · let k := h-t
    have hk : t+k = h := Nat.add_sub_of_le hlt.le
    have hOld : (if t < h then a (t+1) else a t) = a (t+1) := ite_eq_left hlt
    have hNew : (if t < h+1 then a (t+1) else a t) = a (t+1) :=
      ite_eq_left (hlt.trans (Nat.lt_succ_self _))
    have hProducer := hInject κ A hκ (hCap.trans (min_le_left ..)) hA (hWidth _ (le_max_left ..))
      i w χ g base seed t k (a (t+1)) (hg.trans_le (min_le_left ..))
    simp only [hk] at hProducer
    have hFin' := hFin h k
    have hAct' := (hGuard θe (le_max_left ..) h k).1
    simp only [Y, hOld] at hFin' hAct'
    have hb := hProducer hz (hDirs k)
      (by simpa only [M, R, hk] using hFin') (by simpa only [M, R, hk] using hAct')
    have hb' : M (k+1) 1 ρ (Y (h+1) (k+1) 1 - Y h (k+1) 1) ≤
        F * (ENNReal.ofReal (Ce*‖g‖*decay (1/2)^h) * M k 1 A (Y h k 1)) := by
      simpa only [Y, M, R, hk, hOld, hNew] using hb
    refine hb'.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl (hSource h k))).trans ?_)
    have hFactor :
        F * (ENNReal.ofReal (Ce*‖g‖*decay (1/2)^h) * (ENNReal.ofReal (decay (1/8))^k * ENNReal.ofReal B)) =
        Ce' * ENNReal.ofReal (‖g‖*decay (1/2)^h*decay (1/8)^k) := by
      dsimp only [Ce']
      rw [← ENNReal.ofReal_pow (decay_pos _).le,
        ENNReal.ofReal_mul (mul_nonneg hCe.le (norm_nonneg _)), ENNReal.ofReal_mul hCe.le,
        ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (pow_nonneg (decay_pos _).le _)),
        ENNReal.ofReal_mul (norm_nonneg g)]
      ring
    rw [hFactor, ← ENNReal.ofReal_toReal hCe'.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = Ce'.toReal*‖g‖*decay (1/2)^h*decay (1/8)^k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
          (pow_nonneg (decay_pos _).le _)) (pow_nonneg (decay_pos _).le _)

end TiltedIsing.Impl.Reference.Packet7R1
