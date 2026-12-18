-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedTerminalScheduleShift
public import TiltedIsing.Impl.Reference.PlaneTerminalPathReadout
public import TiltedIsing.Impl.Reference.PlaneBirthTrackGrading
import TiltedIsing.Impl.Reference.PlaneBirthInitialDifferenceMass
import TiltedIsing.Impl.Reference.SelectedShortLagRatioShift
import TiltedIsing.Impl.Reference.PositionPlaneSourceStep
import Mathlib.Tactic

/-! # The terminal replacement when the birth itself is terminal -/

public section

open MeasureTheory Metric
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- At lag zero the terminal replacement also changes the amplitude of
the sole incoming marked atom. Its absolute row cost has the same
half-rate as the terminal schedule. -/
theorem selectedPositionPlaneBirthTrackOn_terminalDiagonalRows_le_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ d θ Γ cap : ℝ, 0 < d ∧ 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ cap → 0 < ρ → 20*Real.sqrt Γ ≤ ρ →
      ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (L : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
        (χ : Bool) (t : ℕ) (U : ∀ j, NativePositionWords (L j).2),
      let D := packet7C3SelectedChart P i
      let z := nativeStepRatio D g
      let a := nativeSourceUnitAtomAmplitude D g
      let R : ℝ := ((2 : ℝ)^t)⁻¹
      let B := (nativePositionPlaneBirthLabelsOn L χ t 0).2
      let Y (k : ℕ) : NativePositionWords B := nativePositionPlaneBirthTrackOn L D χ t U z (a k) 0
      let M (m : Fin 2) := nativeJetPlaneFamilyMass (m := m.val) (B.degree m) κ ρ R R (B.directions m)
      g ∈ ball (0 : ℂ) d → (∀ k, ‖z k‖ ≤ 1/201) →
      (∀ m l p, (B.directions m l p).length ≤ 2) →
      M 0 (Y t 0) < ⊤ → ENNReal.ofReal θ * M 0 (Y t 0) ≤ 1/2 →
      ∀ l : NativePositionLocalLabel 1,
      let row (k : ℕ) (V : NativePositionWords B) : NativePositionPlaneMarkedContactIndex B → ℂ := nativePositionPlaneMarkedContactRow B
        (nativePositionShellGeometryPAtRatio D t (z k)) (nativeDivisor D g k) V l
      (∑' τ, ‖row (t+1) (Y (t+1)) τ/a (t+2) - row t (Y t) τ/a (t+1)‖ₑ) ≤
        C*ENNReal.ofReal (‖g‖*decay (1/2)^t) := by
  obtain ⟨S₁, hS₁, hShift⟩ :=
    selectedPositionPlaneMarkedContactRow_terminalShift_le_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂, hS₂, hRate⟩ := selectedNativeShortLagRatioShift_of_proposition10 support hsupport hPrinted
  refine ⟨min S₁ S₂, lt_min hS₁ hS₂, ?_⟩
  intro W b s P hs
  obtain ⟨ds, K, θs, Γs, capS, hds, hK, hθs, hΓs, hCapS, hSchedule⟩ := hShift P (hs.trans (min_le_left ..))
  obtain ⟨dr, H, hdr, hH, hRatio⟩ := hRate P (hs.trans (min_le_right ..))
  obtain ⟨θr, Γr, capR, hθr, _, hCapR, hRead⟩ :=
    selectedPositionPlaneMarkedContactRow_readout_le_of_pathMass P
  let θ := max θs (2*θr)
  let Γ := max Γs Γr
  refine ⟨min ds dr, θ, Γ, min capS capR, lt_min hds hdr, hθs.trans_le (le_max_left ..),
    le_trans hΓs (le_max_left ..), lt_min hCapS hCapR, ?_⟩
  intro κ ρ hκ hCap hρ hWidth
  have hW (G : ℝ) (hG : G ≤ Γ) : 20*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hWidth
  obtain ⟨J, hJ, hObserve⟩ := hRead κ ρ hκ (hCap.trans (min_le_right ..)) hρ (hW _ (le_max_right ..))
  let A := (24/25 : ℝ)*ρ
  let Cₛ := ENNReal.ofReal K * ENNReal.ofReal (((A/2)^2)⁻¹) * ENNReal.ofReal (ρ^2*(4/s.val))
  let Cᵣ := ENNReal.ofReal J * ENNReal.ofReal (ρ^2*(H*(2/s.val)))
  refine ⟨Cₛ+Cᵣ, ENNReal.add_lt_top.mpr ⟨by dsimp only [Cₛ]; finiteness, by dsimp only [Cᵣ]; finiteness⟩, ?_⟩
  intro i g L χ t U D z a R B Y M hg hz hDirs hFin hAct l row
  have hs₀ : 0 < s.val := s.property
  have hR : 0 < R := by dsimp [R]; positivity
  have hOrd (k : ℕ) : Y k 0 = Y t 0 :=
    nativePositionPlaneBirthTrackOn_initialOrdinary_eq L D χ t U z (a k) (a t)
  have hMark (k : ℕ) : M 1 (Y k 1) = ENNReal.ofReal (ρ^2)*‖a k‖ₑ :=
    nativePositionPlaneBirthTrackOn_initialMarkedMass L D χ t U z (a k) κ ρ R hR
  have hMassFin (k : ℕ) (m : Fin 2) : M m (Y k m) < ⊤ := by
    refine Fin.cases (motive := fun m => M m (Y k m) < ⊤) ?_ (fun q => ?_) m
    · rw [hOrd k]
      exact hFin
    · obtain rfl : q = 0 := Fin.eq_zero q
      change M 1 (Y k 1) < ⊤
      rw [hMark k]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top
  have hWin (m : Fin 2) (p) :=
    nativePositionPlane_integral_lt_top_of_mass B κ ρ R hρ hR m (Y (t+1))
      (by rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant]; exact hMassFin _ _) p
  have hNarrow : nativeJetPlaneFamilyMass (B.degree 0) κ A R R (B.directions 0) (Y (t+1) 0) ≤
      M 0 (Y t 0) := by
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hAρ : A ≤ ρ := by dsimp [A]; linarith
    have h := nativePositionPlane_smul_familyMass_le B 0 κ A ρ R hA hR 1
      (by simpa only [norm_one, Real.sqrt_one, mul_one] using hAρ) (Y (t+1))
    simpa only [M, nativeJetPlaneFamilyMass, one_pow, one_smul, hOrd (t+1)] using h
  have hActS : ENNReal.ofReal θs *
      nativeJetPlaneFamilyMass (B.degree 0) κ A R R (B.directions 0) (Y (t+1) 0) ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left θs (2*θr))) hNarrow).trans hAct
  let E := ENNReal.ofReal (‖g‖*decay (1/2)^t)
  let f (τ : NativePositionPlaneMarkedContactIndex B) : ℂ := row (t+1) (Y (t+1)) τ/a (t+2)
  let u (τ : NativePositionPlaneMarkedContactIndex B) : ℂ := row t (Y (t+1)) τ/a (t+1)
  let v (τ : NativePositionPlaneMarkedContactIndex B) : ℂ := row t (Y t) τ/a (t+1)
  change (∑' τ, ‖f τ-v τ‖ₑ) ≤ (Cₛ+Cᵣ)*E
  have hS : (∑' τ, ‖f τ-u τ‖ₑ) ≤ Cₛ*E := by
    have h := hSchedule i g t (ball_subset_ball (min_le_left ..) hg) hz κ hκ.le
      (hCap.trans (min_le_left ..)) B (Y (t+1)) ρ hρ (hW _ (le_max_left ..)) hDirs hWin hActS l
    change _ ≤ ENNReal.ofReal (K*‖g‖*decay (1/2)^t) * ENNReal.ofReal (((A/2)^2)⁻¹) * M 1 (Y (t+1) 1) at h
    refine h.trans ?_
    have hBound := selectedNativeSourceUnitAtomAmplitude_norm_le P i g (t+1) (hz (t+1))
    have hM : M 1 (Y (t+1) 1) ≤ ENNReal.ofReal (ρ^2*(4/s.val)) := by
      rw [hMark, ← ofReal_norm, ENNReal.ofReal_mul (sq_nonneg ρ)]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hBound)
    rw [mul_assoc K, ENNReal.ofReal_mul hK.le]
    refine (mul_le_mul' le_rfl hM).trans_eq ?_
    let Wₑ := ENNReal.ofReal (((A/2)^2)⁻¹)
    let Uₑ := ENNReal.ofReal (ρ^2*(4/s.val))
    change (ENNReal.ofReal K*E)*Wₑ*Uₑ = (ENNReal.ofReal K*Wₑ)*Uₑ*E
    simp only [mul_assoc, mul_left_comm, mul_comm]
  have hR' : (∑' τ, ‖u τ-v τ‖ₑ) ≤ Cᵣ*E := by
    have hActR : ENNReal.ofReal θr*(M 0 (Y (t+1) 0) + M 0 (Y t 0)) ≤ 1/2 := by
      rw [hOrd, ← two_mul, ← mul_assoc, mul_comm (ENNReal.ofReal θr), ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num)]
      simpa only [ENNReal.ofReal_ofNat] using
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right θs (2*θr))) le_rfl).trans hAct
    have h := hObserve i g t (hz t) (hz (t+1)) B (Y (t+1)) (Y t) hDirs
      (fun m => ⟨hMassFin _ m, hMassFin _ m⟩) hActR l
    change _ ≤ ENNReal.ofReal J * (M 1 (Y (t+1) 1-Y t 1) +
      M 1 (Y t 1)*M 0 (Y (t+1) 0-Y t 0)) at h
    refine h.trans ?_
    have hZero : M 0 (Y (t+1) 0-Y t 0) = 0 := by
      simp only [hOrd, sub_self, M, nativeJetPlaneFamilyMass, Pi.zero_apply,
        VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero, tsum_zero]
    have hDiff := nativePositionPlaneBirthTrackOn_initialMarkedDifferenceMass L D χ t U U z z
      (a (t+1)) (a t) κ ρ R hR
    change M 1 (Y (t+1) 1-Y t 1) = _ at hDiff
    rw [hZero, mul_zero, add_zero, hDiff, ← ofReal_norm,
      selectedNativeSourceUnitAtomAmplitude_sub_norm P i g t]
    have hδ := (hRatio i t g (ball_subset_ball (min_le_right ..) hg)).1
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hδ (by positivity))))).trans_eq ?_
    dsimp only [Cᵣ, E]
    rw [show H*‖g‖*decay (1/2)^t*(2/s.val) = (H*(2/s.val))*(‖g‖*decay (1/2)^t) by ring,
      ENNReal.ofReal_mul (show 0 ≤ H*(2/s.val) by positivity), ENNReal.ofReal_mul (sq_nonneg ρ)]
    ac_rfl
  calc
    _ ≤ ∑' τ, (‖f τ-u τ‖ₑ + ‖u τ-v τ‖ₑ) := by
      refine ENNReal.tsum_le_tsum fun τ => ?_
      calc
        ‖f τ-v τ‖ₑ = ‖(f τ-u τ)+(u τ-v τ)‖ₑ := by rw [sub_add_sub_cancel]
        _ ≤ _ := enorm_add_le _ _
    _ ≤ _ := by rw [ENNReal.tsum_add, add_mul]; exact add_le_add hS hR'

end TiltedIsing.Impl.Reference.Packet7R1
