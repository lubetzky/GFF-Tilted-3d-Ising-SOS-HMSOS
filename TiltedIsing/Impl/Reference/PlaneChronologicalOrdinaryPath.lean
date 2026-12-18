-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneChronologicalOrdinaryInjection
public import TiltedIsing.Impl.Reference.PlaneChronologicalOrdinaryMemory
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import Mathlib.Tactic

/-! # The ordinary path from a chronological shell change -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The ordinary memory of a changed shell is bounded at each depth,
including the first depth after injection and the depths before it. -/
theorem selectedPositionPlaneChronological_ordinaryPath_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d θ Γ cap : ℝ, 0 < d ∧ 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
      ∀ κ A B : ℝ, 0 < κ → κ ≤ cap → 0 < A → 20*Real.sqrt Γ ≤ A → 0 ≤ B →
      let ρ := (24/25 : ℝ)^2*A
      ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 →
      ∃ K > 0, ∀ i w (g : ℂ) (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
        (seed : NativePositionWords base.2) (h : ℕ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let entry k := (nativeStepRatio D g k, nativeDivisor D g (k+1),
        nativePositionPrescribedContacts D g w (k+1))
      let Y cut := nativePositionPlanePrescribedTrack base D 0 seed
        (fun k => if k < cut then entry (k+1) else entry k)
      let L := nativePositionTrackLabels base
      let R (k : ℕ) : ℝ := ((2 : ℝ)^k)⁻¹
      let mass (k : ℕ) (m : Fin 2) (width : ℝ) :=
        nativeJetPlaneFamilyMass (m := m.val) ((L k).2.degree m) κ width (R k) (R k) ((L k).2.directions m)
      let E k := ∑' l, max
        (nativePositionPlaneLabelMass κ ρ (R k) ((L k).2.directions 0 l) (Y (h+1) k 0 l))
        (nativePositionPlaneLabelMass κ ρ (R k) ((L k).2.directions 0 l) (Y h k 0 l))
      (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/201) →
      (∀ m l p, (base.2.directions m l p).length ≤ 2) →
      (∀ cut k m, mass k m A (Y cut k m) < ⊤) →
      (∀ cut k, mass k 0 A (Y cut k 0) ≤ ENNReal.ofReal B ∧
        ENNReal.ofReal θ * mass k 0 A (Y cut k 0) ≤ 1/2) →
      (∀ k, ENNReal.ofReal θ * E k ≤ 1/2 ∧
        320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * E k ≤ 1/100) →
      ∀ k, mass k 0 ρ (Y (h+1) k 0 - Y h k 0) ≤
        ENNReal.ofReal (K*‖g‖*decay (1/2)^h*decay (7/8)^(k-h)) := by
  obtain ⟨S, hS, hInjection⟩ :=
    selectedPositionPlaneChronological_ordinaryInjection_le_of_proposition10 support hsupport hPrinted
  refine ⟨S, hS, ?_⟩
  intro W b s P hs
  obtain ⟨d, C, θi, Γi, capI, hd, _, hθi, hΓi, hCapI, hInj⟩ := hInjection P hs
  obtain ⟨θm, Γm, capM, _, _, hCapM, hMemory⟩ :=
    selectedPositionPlaneChronological_ordinaryDifference_le_of_injection P
  let θ := max θi θm
  let Γ := max Γi Γm
  refine ⟨d, θ, Γ, min capI capM, hd, hθi.trans_le (le_max_left ..),
    hΓi.trans (le_max_left ..), lt_min hCapI hCapM, ?_⟩
  intro κ A B hκ hCap hA hWidth hB ρ hUnary
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρA : ρ ≤ A := by dsimp [ρ]; nlinarith
  have hWi : 20*Real.sqrt Γi ≤ A :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left Γi Γm)) (by norm_num)).trans hWidth
  have hWm : 16*Real.sqrt Γm ≤ ρ := by
    have h := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γi Γm))
      (by norm_num : (0 : ℝ) ≤ 20)).trans hWidth
    dsimp only [ρ]
    nlinarith [Real.sqrt_nonneg Γm]
  have hT : 0 ≤ nativePositionPlaneTrimConstant κ := nativePositionPlaneTrimConstant_nonneg κ
  have hUnaryM : ENNReal.ofReal (512*Γm/ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/100 := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hUnary
    gcongr
    exact le_max_right ..
  obtain ⟨I, hI, hStep⟩ := hInj κ A B hκ (hCap.trans (min_le_left ..)) hA hWi hB
  let T := nativePositionPlaneTrimConstant κ
  let F := (3/5 : ℝ) + 1/100 + 1/100 + 32*T
  let r := decay (7/8)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hr : 0 < r := decay_pos _
  let K := I*(1 + r⁻¹ + F/r^2)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro i w g base seed h hg D entry Y L R mass E hz hDirs hFin hMass hAct k
  have hθI := ENNReal.ofReal_le_ofReal (le_max_left θi θm)
  have hθM := ENNReal.ofReal_le_ofReal (le_max_right θi θm)
  have hChange := hStep i w g base seed h hg hz
    (nativePositionTrackLabels_directions_length_le_two base hDirs h) (hFin h h)
    (hMass h h).1 (hMass h (h+1)).1
    ((mul_le_mul' hθI le_rfl).trans (hMass h h).2)
  have hSmaller (cut k : ℕ) (m : Fin 2) : mass k m ρ (Y cut k m) < ⊤ := by
    have hk : 0 < R k := by dsimp [R]; positivity
    have h := nativePositionPlane_smul_familyMass_le (L k).2 m κ ρ A (R k) hρ.le hk 1
      (by simpa only [norm_one, Real.sqrt_one, mul_one] using hρA) (Y cut k)
    have h' : mass k m ρ (Y cut k m) ≤ mass k m A (Y cut k m) := by
      simpa only [mass, nativeJetPlaneFamilyMass, one_pow, one_smul] using h
    exact h'.trans_lt (hFin cut k m)
  let J := I*‖g‖*decay (1/2)^h
  have hHalf := decay_pos (1/2)
  obtain ⟨hBefore, hAfter⟩ := hMemory κ ρ hκ (hCap.trans (min_le_right ..)) hρ hWm hUnaryM i g w
    base seed h hz hDirs (fun k _ m => ⟨hSmaller (h+1) k m,hSmaller h k m⟩)
    (fun k _ => ⟨(mul_le_mul' hθM le_rfl).trans (hAct k).1,
      (mul_le_mul' (mul_le_mul' le_rfl hθM) le_rfl).trans (hAct k).2⟩) _ hChange
  rcases le_or_gt k h with hkh | hkh
  · exact (hBefore k hkh).le.trans zero_le
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkh) with hEq | hLt
  · subst k
    refine hChange.trans (ENNReal.ofReal_le_ofReal ?_)
    have hIndex : h+1-h = 1 := by omega
    rw [hIndex, pow_one]
    have hIK : I/r ≤ K := by
      rw [div_eq_mul_inv]
      dsimp only [K]
      gcongr
      linarith [show 0 ≤ F/r^2 by positivity]
    rw [div_le_iff₀ hr] at hIK
    calc
      _ ≤ (K*r)*‖g‖*decay (1/2)^h := by gcongr
      _ = _ := by ring
  · let v := k-(h+2)
    have hk : k = h+2+v := by dsimp only [v]; omega
    have hrK : I*F/r^2 ≤ K := by
      rw [mul_div_assoc]
      dsimp only [K]
      gcongr
      linarith [inv_nonneg.mpr hr.le]
    rw [div_le_iff₀ (sq_pos_of_pos hr)] at hrK
    have hF' : (((3/5 : ℝ≥0∞) + 1/100 + 1/100) + 32*ENNReal.ofReal T) =
        ENNReal.ofReal F := by
      dsimp only [F]
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_add (by norm_num) (by norm_num),
        ENNReal.ofReal_add (by norm_num) (by norm_num)]
      simp only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 5),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 100),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hk]
    refine (hAfter v).trans ?_
    change ENNReal.ofReal r^v * (((3/5 : ℝ≥0∞) + 1/100 + 1/100) + 32*ENNReal.ofReal T) *
      ENNReal.ofReal J ≤ ENNReal.ofReal (K*‖g‖*decay (1/2)^h*r^(h+2+v-h))
    have hIndex : h+2+v-h = v+2 := by omega
    rw [hIndex, hF', ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr.le _) hF), pow_add]
    apply ENNReal.ofReal_le_ofReal
    change r^v*F*J ≤ K*‖g‖*decay (1/2)^h*(r^v*r^2)
    dsimp only [J]
    calc
      _ = (I*F)*(‖g‖*decay (1/2)^h*r^v) := by ring
      _ ≤ (K*r^2)*(‖g‖*decay (1/2)^h*r^v) := by gcongr
      _ = _ := by ring

end TiltedIsing.Impl.Reference.Packet7R1
